/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Projective.SectionKernel
public import TauCeti.Algebra.Module.Submodule.Modification.Basic
import Mathlib.Algebra.Module.Torsion.Basic
public import QPainleve.Algebra.Module.Projective.Subquotient

/-!
# Lattice modification by section quotients

A section supports a finite sequence of elementary modifications of either sign.
Each elementary quotient is projective over the base and killed by a
local parameter. Finiteness and projectivity pass from the upper lattice to the
lower lattice. The parameter bound forces finiteness of the relative quotient over the base.
-/

public section

namespace Submodule

open scoped Pointwise TensorProduct

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    {t : A} {L N : Submodule A M} {k : ℕ}

/-- Projectivity passes to the kernel of a projective section quotient,
including for infinitely generated lattices. -/
theorem projective_of_section_quotient (L : Submodule A M)
    [Module.Projective A M] [Module.Projective R (M ⧸ L)]
    (hr : IsLeftRegular t)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : ∀ x : M, t ^ k • x ∈ L) : Module.Projective A L := by
  have ht' := (Module.isTorsionBy_quotient_iff L _).mpr ht
  have hi : IsSMulRegular (A ⊗[R] (M ⧸ L)) t := by
    have hc := Module.Flat.rTensor_preserves_injective_linearMap (M := M ⧸ L)
      (LinearMap.mulLeft R t) hr
    intro x y he
    apply hc
    change ((Algebra.lsmul R R A t).rTensor (M ⧸ L)) x =
      ((Algebra.lsmul R R A t).rTensor (M ⧸ L)) y
    simpa only [TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor] using he
  exact TauCeti.projective_of_koszulDiff_injective
    (LinearMap.koszulDiff_injective_of_pow_smul_eq_zero hi ht')
    (LinearMap.range_koszulDiff_of_section hs ht')

/-- Projectivity passes down an inclusion with projective section quotient. -/
theorem projective_of_le_section {N L : Submodule A M} (h : N ≤ L)
    [Module.Projective A L] [Module.Projective R (L ⧸ N.comap L.subtype)]
    (hr : IsLeftRegular t)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : ∀ x ∈ L, t ^ k • x ∈ N) : Module.Projective A N := by
  let := projective_of_section_quotient (N.comap L.subtype) hr hs (fun x ↦ ht x x.property)
  exact Module.Projective.of_equiv (comapSubtypeEquivOfLe h)

/-- A submodule of a finite projective module with projective section quotient is
again finite projective. This is the one-step negative modification. -/
theorem finite_projective_of_section_quotient (L : Submodule A M)
    [Module.Finite A M] [Module.Projective A M]
    [Module.Projective R (M ⧸ L)]
    (hr : IsLeftRegular t)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : ∀ x : M, t ^ k • x ∈ L) :
    Module.Finite A L ∧ Module.Projective A L := by
  have ht' := (Module.isTorsionBy_quotient_iff L _).mpr ht
  let := Module.Finite.of_surjective (Algebra.linearMap R (A ⧸ Ideal.span {t})) hs
  let := Module.finite_of_section (R := R) ht'
  let := Module.finitePresentation_of_projective R (M ⧸ L)
  have := Module.finitePresentation_of_section hs ht'
  have hfg := Module.FinitePresentation.fg_ker L.mkQ L.mkQ_surjective
  rw [ker_mkQ] at hfg
  exact ⟨Module.Finite.iff_fg.mpr hfg, projective_of_section_quotient L hr hs ht⟩

/-- A step between submodules in a common ambient space preserves finite
projectivity by testing just the section quotient. -/
theorem finite_projective_of_le_section {N L : Submodule A M} (h : N ≤ L)
    [Module.Finite A L] [Module.Projective A L]
    [Module.Projective R (L ⧸ N.comap L.subtype)]
    (hr : IsLeftRegular t)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : ∀ x ∈ L, t ^ k • x ∈ N) :
    Module.Finite A N ∧ Module.Projective A N := by
  have hg (x : L) : t ^ k • x ∈ N.comap L.subtype := ht x x.property
  obtain ⟨hfin, hp⟩ := finite_projective_of_section_quotient _ hr hs hg
  have he := Submodule.comapSubtypeEquivOfLe h
  exact ⟨Module.Finite.equiv he, Module.Projective.of_equiv he⟩

/-- Descending elementary modifications give a finite projective modification
bounded below by the indicated parameter power. -/
theorem finite_projective_of_section_flag (L : ℕ → Submodule A M) (d : ℕ)
    (hr : IsLeftRegular t)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    [Module.Finite A (L 0)] [Module.Projective A (L 0)]
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (ht : ∀ i < d, ∀ x ∈ L i, t • x ∈ L (i + 1))
    (hp : ∀ i < d, Module.Projective R (L i ⧸ (L (i + 1)).comap (L i).subtype)) :
    Module.Finite A (L d) ∧ Module.Projective A (L d) ∧
      IsModificationAlong (Ideal.span {t}) (L 0) (L d) ∧ L d ≤ L 0 ∧ t ^ d • L 0 ≤ L d := by
  have hb (x : M) (hx : x ∈ L 0) : ∀ i ≤ d, t ^ i • x ∈ L i := by
    intro i hi
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [pow_succ', mul_smul]
      exact ht i hi _ (ih (Nat.le_of_succ_le hi))
  have hi : ∀ i ≤ d, L i ≤ L 0 ∧ Module.Finite A (L i) ∧ Module.Projective A (L i) := by
    intro i hi
    induction i with
    | zero => exact ⟨le_rfl, inferInstance, inferInstance⟩
    | succ i ih =>
      obtain ⟨hi', hf, hP⟩ := ih (Nat.le_of_succ_le hi)
      let := hp i hi
      refine ⟨(hle i hi).trans hi', finite_projective_of_le_section (hle i hi) hr hs (k := 1) ?_⟩
      simpa only [pow_one] using ht i hi
  obtain ⟨hl, hF, hP⟩ := hi d le_rfl
  refine ⟨hF, hP, isModificationAlong_span_singleton_iff.mpr ⟨d,
    (fun x hx ↦ hb x hx _ le_rfl), fun x hx ↦ (L 0).smul_mem _ (hl hx)⟩, hl, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact hb y hy _ le_rfl

/-- A positive modification can be tested after multiplying the enlarged lattice
by the section parameter. Its complementary section quotient has to be a vector
bundle on the base. Multiplication need only be injective on the larger lattice. -/
theorem finite_projective_of_section_enlargement (hle : L ≤ N)
    [Module.Finite A L] [Module.Projective A L]
    [Module.Projective R (L ⧸ (t ^ k • N).comap L.subtype)]
    (hr : IsLeftRegular t) (hreg : Set.InjOn (fun x : M ↦ t ^ k • x) N)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : t ^ k • N ≤ L) : Module.Finite A N ∧ Module.Projective A N := by
  obtain ⟨hf, hp⟩ := finite_projective_of_le_section ht hr hs
    (fun x hx ↦ smul_mem_pointwise_smul x (t ^ k) _ (hle hx))
  let f := DistribSMul.toLinearMap A M (t ^ k)
  let he := LinearEquiv.ofBijective (f.submoduleMap N)
    ⟨LinearMap.submoduleMap_injective_of_injOn hreg, f.submoduleMap_surjective N⟩
  exact ⟨Module.Finite.equiv he.symm, Module.Projective.of_equiv he.symm⟩

/-- Ascending elementary modifications tested on the complementary quotients
preserve finite projectivity and stay within the predicted parameter powers. -/
theorem finite_projective_of_section_enlargement_flag (L : ℕ → Submodule A M) (d : ℕ)
    (hr : IsLeftRegular t)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    [Module.Finite A (L 0)] [Module.Projective A (L 0)]
    (hle : ∀ i < d, L i ≤ L (i + 1))
    (ht : ∀ i < d, t • L (i + 1) ≤ L i)
    (hreg : Set.InjOn (fun x : M ↦ t • x) (L d))
    (hp : ∀ i < d, Module.Projective R (L i ⧸ (t • L (i + 1)).comap (L i).subtype)) :
    Module.Finite A (L d) ∧ Module.Projective A (L d) ∧
      IsModificationAlong (Ideal.span {t}) (L 0) (L d) ∧ L 0 ≤ L d ∧ t ^ d • L d ≤ L 0 := by
  induction d with
  | zero => exact ⟨inferInstance, inferInstance, .refl _ _, le_rfl, by simp⟩
  | succ d ih =>
    have hd := Nat.lt_succ_self d
    obtain ⟨hfin, hp', _, hinc, hb⟩ := ih (fun i hi ↦ hle i (hi.trans hd))
      (fun i hi ↦ ht i (hi.trans hd)) (hreg.mono (hle d hd))
      (fun i hi ↦ hp i (hi.trans hd))
    let _ : Module.Projective R (L d ⧸ (t ^ 1 • L (d + 1)).comap (L d).subtype) := by
      rw [pow_one]
      exact hp d hd
    obtain ⟨hF, hP⟩ := finite_projective_of_section_enlargement (hle d hd) hr
      (k := 1) (by simpa using hreg) hs (by simpa using ht d hd)
    have hpow (x : M) (hx : x ∈ L (d + 1)) : t ^ (d + 1) • x ∈ L 0 := by
      rw [pow_succ, mul_smul]
      exact hb (smul_mem_pointwise_smul _ _ _ (ht d hd (smul_mem_pointwise_smul _ _ _ hx)))
    have hh := hinc.trans (hle d hd)
    refine ⟨hF, hP, isModificationAlong_span_singleton_iff.mpr ⟨d + 1,
      fun x hx ↦ (L (d + 1)).smul_mem _ (hh hx), hpow⟩, hh, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact hpow y hy

end Submodule
