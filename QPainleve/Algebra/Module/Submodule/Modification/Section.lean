/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Projective.SectionKernel
public import TauCeti.Algebra.Module.Submodule.Modification.Basic
import TauCeti.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Lattice modification by section quotients

A section supports a finite sequence of elementary modifications of either sign.
Each elementary quotient is projective and finite over the base and killed by a
local parameter. Finiteness and projectivity pass from the upper lattice to the
lower lattice. The total quotient of a descending flag is finite projective over the base.
-/

public section

namespace Submodule

open scoped Pointwise

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    {t : A} {L N : Submodule A M} {k : ℕ}

/-- A submodule of a finite projective module with projective section quotient is
again finite projective. This is the one-step negative modification. -/
theorem finite_projective_of_section_quotient (L : Submodule A M)
    [Module.Finite A M] [Module.Projective A M]
    [Module.Finite R (M ⧸ L)] [Module.Projective R (M ⧸ L)]
    (hr : IsLeftRegular t)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : ∀ x : M, t ^ k • x ∈ L) :
    Module.Finite A L ∧ Module.Projective A L := by
  have ht' (x : M ⧸ L) : t ^ k • x = 0 := by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective x
    rw [← map_smul, mkQ_apply, Quotient.mk_eq_zero]
    exact ht x
  let := Module.finitePresentation_of_projective R (M ⧸ L)
  have := Module.finitePresentation_of_section hs ht'
  have hfg := Module.FinitePresentation.fg_ker L.mkQ L.mkQ_surjective
  rw [ker_mkQ] at hfg
  exact ⟨Module.Finite.iff_fg.mpr hfg, TauCeti.projective_of_koszulDiff_injective
    (LinearMap.koszulDiff_injective_of_pow_smul_eq_zero hr ht')
    (LinearMap.range_koszulDiff_of_section hs ht')⟩

/-- A step between submodules in a common ambient space preserves finite
projectivity by testing just the section quotient. -/
theorem finite_projective_of_le_section {N L : Submodule A M} (h : N ≤ L)
    [Module.Finite A L] [Module.Projective A L]
    [Module.Finite R (L ⧸ N.comap L.subtype)] [Module.Projective R (L ⧸ N.comap L.subtype)]
    (hr : IsLeftRegular t)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : ∀ x ∈ L, t ^ k • x ∈ N) :
    Module.Finite A N ∧ Module.Projective A N := by
  have hg (x : L) : t ^ k • x ∈ N.comap L.subtype := ht x x.property
  obtain ⟨hfin, hp⟩ := finite_projective_of_section_quotient _ hr hs hg
  have he := Submodule.comapSubtypeEquivOfLe h
  exact ⟨Module.Finite.equiv he, Module.Projective.of_equiv he⟩

/-- Finite projectivity of two successive relative quotients gives finite projectivity
of the full quotient. The two quotients split over the base. -/
theorem finite_projective_subquotient_trans {U : Submodule A M} (h : L ≤ U) (hn : N ≤ L)
    [Module.Finite R (U ⧸ L.comap U.subtype)] [Module.Projective R (U ⧸ L.comap U.subtype)]
    [Module.Finite R (L ⧸ N.comap L.subtype)] [Module.Projective R (L ⧸ N.comap L.subtype)] :
    Module.Finite R (U ⧸ N.comap U.subtype) ∧ Module.Projective R (U ⧸ N.comap U.subtype) := by
  let p := N.comap U.subtype
  let q := L.comap U.subtype
  have hpq : p ≤ q := comap_mono hn
  let f := p.mkQ.comp (inclusion h)
  have hk : f.ker = N.comap L.subtype := by
    rw [show f = _ from rfl, LinearMap.ker_comp, ker_mkQ]
    rfl
  have him : f.range = q.map p.mkQ := by
    rw [show f = _ from rfl, LinearMap.range_comp, range_inclusion]
  let e := (quotEquivOfEq _ _ hk.symm).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ him))
  let B := q.map p.mkQ
  let E₁ : (L ⧸ N.comap L.subtype) ≃ₗ[R] (B.restrictScalars R) := e.restrictScalars R
  let := Module.Finite.equiv E₁
  let := Module.Projective.of_equiv E₁
  let ε := (Quotient.restrictScalarsEquiv R B).trans
    ((quotientQuotientEquivQuotient p q hpq).restrictScalars R)
  let := Module.Finite.equiv ε.symm
  let := Module.Projective.of_equiv ε.symm
  let π := (B.restrictScalars R).mkQ
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (B.restrictScalars R).range_mkQ
  let E := π.equivProdKerOfRightInverse s (fun a ↦ LinearMap.congr_fun hs a)
  have he : π.ker = B.restrictScalars R := (B.restrictScalars R).ker_mkQ
  let := Module.Finite.equiv (LinearEquiv.ofEq _ _ he.symm)
  let := Module.Projective.of_equiv (LinearEquiv.ofEq _ _ he.symm)
  exact ⟨Module.Finite.equiv E.symm, Module.Projective.of_equiv E.symm⟩

/-- The total quotient of a finite descending flag with finite projective
successive quotients is finite projective over the ground ring. -/
theorem finite_projective_subquotient_flag (L : ℕ → Submodule A M) (d : ℕ)
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (hf : ∀ i < d, Module.Finite R (L i ⧸ (L (i + 1)).comap (L i).subtype))
    (hp : ∀ i < d, Module.Projective R (L i ⧸ (L (i + 1)).comap (L i).subtype)) :
    L d ≤ L 0 ∧ Module.Finite R (L 0 ⧸ (L d).comap (L 0).subtype) ∧
      Module.Projective R (L 0 ⧸ (L d).comap (L 0).subtype) := by
  induction d with
  | zero =>
    rw [comap_subtype_self]
    exact ⟨le_rfl, inferInstance, inferInstance⟩
  | succ d ih =>
    have hd := Nat.lt_succ_self d
    obtain ⟨hl, hf', hp'⟩ := ih (fun i hi ↦ hle i (hi.trans hd))
      (fun i hi ↦ hf i (hi.trans hd)) (fun i hi ↦ hp i (hi.trans hd))
    let := hf d hd
    let := hp d hd
    exact ⟨(hle d hd).trans hl, finite_projective_subquotient_trans hl (hle d hd)⟩

/-- Descending elementary modifications give a finite projective modification
bounded below by the indicated parameter power. -/
theorem finite_projective_of_section_flag (L : ℕ → Submodule A M) (d : ℕ)
    (hr : IsLeftRegular t)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    [Module.Finite A (L 0)] [Module.Projective A (L 0)]
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (ht : ∀ i < d, ∀ x ∈ L i, t • x ∈ L (i + 1))
    (hf : ∀ i < d, Module.Finite R (L i ⧸ (L (i + 1)).comap (L i).subtype))
    (hp : ∀ i < d, Module.Projective R (L i ⧸ (L (i + 1)).comap (L i).subtype)) :
    Module.Finite A (L d) ∧ Module.Projective A (L d) ∧
      IsModificationAlong (Ideal.span {t}) (L 0) (L d) ∧ L d ≤ L 0 ∧ t ^ d • L 0 ≤ L d := by
  obtain ⟨hl, hf', hp'⟩ := finite_projective_subquotient_flag L d hle hf hp
  have hb (x : M) (hx : x ∈ L 0) : ∀ i ≤ d, t ^ i • x ∈ L i := by
    intro i hi
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [pow_succ', mul_smul]
      exact ht i hi _ (ih (Nat.le_of_succ_le hi))
  obtain ⟨hF, hP⟩ := finite_projective_of_le_section hl hr hs (k := d)
    (fun x hx ↦ hb x hx _ le_rfl)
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
    [Module.Finite R (L ⧸ (t ^ k • N).comap L.subtype)]
    [Module.Projective R (L ⧸ (t ^ k • N).comap L.subtype)]
    (hr : IsLeftRegular t) (hreg : Set.InjOn (fun x : M ↦ t ^ k • x) N)
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (ht : t ^ k • N ≤ L) : Module.Finite A N ∧ Module.Projective A N := by
  obtain ⟨hf, hp⟩ := finite_projective_of_le_section ht hr hs
    (fun x hx ↦ smul_mem_pointwise_smul x (t ^ k) _ (hle hx))
  let f := (DistribSMul.toLinearMap A M (t ^ k)).comp N.subtype
  have hi : Function.Injective f :=
    fun x y h ↦ Subtype.ext (hreg x.property y.property h)
  have he : N ≃ₗ[A] (t ^ k • N : Submodule A M) :=
    (LinearEquiv.ofInjective f hi).trans (LinearEquiv.ofEq _ _ (by
      rw [show f = _ from rfl, LinearMap.range_comp, range_subtype, pointwise_smul_def]))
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
    (hf : ∀ i < d, Module.Finite R (L i ⧸ (t • L (i + 1)).comap (L i).subtype))
    (hp : ∀ i < d, Module.Projective R (L i ⧸ (t • L (i + 1)).comap (L i).subtype)) :
    Module.Finite A (L d) ∧ Module.Projective A (L d) ∧
      IsModificationAlong (Ideal.span {t}) (L 0) (L d) ∧ L 0 ≤ L d ∧ t ^ d • L d ≤ L 0 := by
  induction d with
  | zero => exact ⟨inferInstance, inferInstance, .refl _ _, le_rfl, by simp⟩
  | succ d ih =>
    have hd := Nat.lt_succ_self d
    obtain ⟨hfin, hp', _, hinc, hb⟩ := ih (fun i hi ↦ hle i (hi.trans hd))
      (fun i hi ↦ ht i (hi.trans hd)) (hreg.mono (hle d hd))
      (fun i hi ↦ hf i (hi.trans hd)) (fun i hi ↦ hp i (hi.trans hd))
    let _ : Module.Finite R (L d ⧸ (t ^ 1 • L (d + 1)).comap (L d).subtype) := by
      rw [pow_one]
      exact hf d hd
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
