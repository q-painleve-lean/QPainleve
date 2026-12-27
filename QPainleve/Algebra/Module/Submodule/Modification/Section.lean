/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Projective.SectionKernel
public import QPainleve.LinearAlgebra.TensorProduct.SectionKernel
public import TauCeti.Algebra.Module.Submodule.Modification.Basic

/-!
# Lattice modification by section quotients

A section supports a finite sequence of elementary modifications of either sign.
Each elementary quotient is projective and finite over the base and killed by a
local parameter. Finiteness and projectivity pass from the upper lattice to the
lower lattice. Each inclusion stays injective after arbitrary changes of the
coefficient ring.
-/

public section

open scoped TensorProduct

namespace Submodule

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    {t : A} {L N : Submodule A M}

/-- A submodule of a finite projective module with projective section quotient is
again finite projective. This is the one-step negative modification. -/
theorem finite_projective_of_section_quotient (L : Submodule A M)
    [Module.Finite A M] [Module.Projective A M]
    [Module.Finite R (M ⧸ L)] [Module.Projective R (M ⧸ L)]
    (hr : IsLeftRegular t)
    (hs : ∀ a : A, ∃ r : R, ∃ b : A, a = algebraMap R A r + t * b)
    (ht : ∀ x : M, t • x ∈ L) :
    Module.Finite A L ∧ Module.Projective A L := by
  have ht' (x : M ⧸ L) : t • x = 0 := by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective x
    rw [← map_smul, mkQ_apply, Quotient.mk_eq_zero]
    exact ht x
  let := Module.finitePresentation_of_projective R (M ⧸ L)
  have hfg := L.mkQ.fg_ker_of_section L.mkQ_surjective hs ht'
  have hp := L.mkQ.projective_ker_of_regular_section L.mkQ_surjective hr hs ht'
  rw [ker_mkQ] at hfg hp
  exact ⟨Module.Finite.iff_fg.mpr hfg, hp⟩

/-- A step between submodules in a common ambient space preserves finite
projectivity by testing just the section quotient. -/
theorem finite_projective_of_le_section {N L : Submodule A M} (h : N ≤ L)
    [Module.Finite A L] [Module.Projective A L]
    [Module.Finite R (L ⧸ N.comap L.subtype)] [Module.Projective R (L ⧸ N.comap L.subtype)]
    (hr : IsLeftRegular t)
    (hs : ∀ a : A, ∃ r : R, ∃ b : A, a = algebraMap R A r + t * b)
    (ht : ∀ x ∈ L, t • x ∈ N) :
    Module.Finite A N ∧ Module.Projective A N := by
  have hg (x : L) : t • x ∈ N.comap L.subtype := ht x x.property
  obtain ⟨hfin, hp⟩ := finite_projective_of_section_quotient _ hr hs hg
  have he := Submodule.comapSubtypeEquivOfLe h
  exact ⟨Module.Finite.equiv he, Module.Projective.of_equiv he⟩

/-- A finite descending chain of modifications with projective section quotients
preserves finite projectivity and stays between the corresponding parameter powers. -/
theorem finite_projective_of_section_flag (L : ℕ → Submodule A M) (d : ℕ)
    (hr : IsLeftRegular t)
    (hs : ∀ a : A, ∃ r : R, ∃ b : A, a = algebraMap R A r + t * b)
    [Module.Finite A (L 0)] [Module.Projective A (L 0)]
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (ht : ∀ i < d, ∀ x ∈ L i, t • x ∈ L (i + 1))
    (hf : ∀ i < d, Module.Finite R (L i ⧸ (L (i + 1)).comap (L i).subtype))
    (hp : ∀ i < d, Module.Projective R (L i ⧸ (L (i + 1)).comap (L i).subtype)) :
    Module.Finite A (L d) ∧ Module.Projective A (L d) ∧
      IsModificationAlong (Ideal.span {t}) (L 0) (L d) ∧
      L d ≤ L 0 ∧ (∀ x ∈ L 0, t ^ d • x ∈ L d) := by
  induction d with
  | zero => exact ⟨inferInstance, inferInstance, .refl _ _, le_rfl, by simp⟩
  | succ d ih =>
    have hdd := Nat.lt_succ_self d
    obtain ⟨hfd, hpd, _, hd, hx⟩ := ih (fun i hi ↦ hle i (hi.trans hdd))
      (fun i hi ↦ ht i (hi.trans hdd)) (fun i hi ↦ hf i (hi.trans hdd))
      (fun i hi ↦ hp i (hi.trans hdd))
    let := hf d hdd
    let := hp d hdd
    obtain ⟨hff, hpp⟩ := finite_projective_of_le_section (hle d hdd) hr hs (ht d hdd)
    have hinc := (hle d hdd).trans hd
    have hpow (x : M) (h₀ : x ∈ L 0) : t ^ (d + 1) • x ∈ L (d + 1) := by
      rw [pow_succ', mul_smul]
      exact ht d hdd _ (hx x h₀)
    exact ⟨hff, hpp, isModificationAlong_span_singleton_iff.mpr
      ⟨d + 1, hpow, fun x hx ↦ (L 0).smul_mem _ (hinc hx)⟩, hinc, hpow⟩

open scoped Pointwise

/-- A positive modification can be tested after multiplying the enlarged lattice
by the section parameter. Its complementary section quotient has to be a vector
bundle on the base. Multiplication need only be injective on the larger lattice. -/
theorem finite_projective_of_section_enlargement (hle : L ≤ N)
    [Module.Finite A L] [Module.Projective A L]
    [Module.Finite R (L ⧸ (t • N).comap L.subtype)]
    [Module.Projective R (L ⧸ (t • N).comap L.subtype)]
    (hr : IsLeftRegular t) (hreg : Set.InjOn (fun x : M ↦ t • x) N)
    (hs : ∀ a : A, ∃ r : R, ∃ b : A, a = algebraMap R A r + t * b)
    (ht : t • N ≤ L) : Module.Finite A N ∧ Module.Projective A N := by
  obtain ⟨hf, hp⟩ := finite_projective_of_le_section ht hr hs
    (fun x hx ↦ smul_mem_pointwise_smul x t _ (hle hx))
  let f := (DistribSMul.toLinearMap A M t).comp N.subtype
  have hi : Function.Injective f :=
    fun x y h ↦ Subtype.ext (hreg x.property y.property h)
  have he : N ≃ₗ[A] (t • N : Submodule A M) :=
    (LinearEquiv.ofInjective f hi).trans (LinearEquiv.ofEq _ _ (by
      rw [show f = _ from rfl, LinearMap.range_comp, range_subtype, pointwise_smul_def]))
  exact ⟨Module.Finite.equiv he.symm, Module.Projective.of_equiv he.symm⟩

end Submodule
