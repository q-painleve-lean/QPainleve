/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Jet.Diagonal
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Completion
public import QPainleve.RingTheory.PowerSeries.PolynomialCompletion
public import QPainleve.RingTheory.AdicCompletion.BoundedQuotient
import TauCeti.RingTheory.Length

/-!
# Completed positive steps

The completed interval from one cut to any deeper cut records the
original subquotient, not just intervals of a whole number of periods.
Simultaneous approximation splits the power series extension of a finite
projective polynomial lattice into the completions of the individual rows.
-/

public noncomputable section

open scoped PowerSeries Pointwise
open Polynomial Submodule AdicCompletion

namespace QPainleve

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z" => (X : R[X])
local notation "I" => Ideal.span (singleton z : Set R[X])
local notation "Pos" => {i // 0 < b i}
local notation "P" => positiveStep ha hs
local notation "incl(" i "," h ")" => Submodule.inclusion (antitone_positiveStep ha hs i h)

section Interval

variable (hz : Function.Surjective fun x : M ↦ (X : R[X]) • x)
    (i : {i // 0 < b i}) {n l : ℤ} (h : n ≤ l)

include hz in
/-- The order-`k` bound lies in the deeper step as soon as its
weighted width covers the interval. -/
theorem pow_smul_top_le_range_inclusion_positiveStep {k : ℕ} (hk : l ≤ n + k • b i) :
    (I) ^ k • (⊤ : Submodule R[X] (P i n)) ≤ LinearMap.range incl(i,h) := by
  rw [range_inclusion, Ideal.span_singleton_pow, ideal_span_singleton_smul,
    ← TauCeti.range_lsmul_eq_smul_top, ← TauCeti.comap_subtype_map_lsmul,
    map_lsmul_eq_smul, X_pow_smul_positiveStep ha hs hz]
  exact comap_mono (antitone_positiveStep ha hs i hk)

private theorem width_le (h : n ≤ l) :
    l ≤ n + (l - n).toNat • b i := by
  rw [nsmul_eq_mul, Int.toNat_sub_of_le h]
  have hi : 1 ≤ b i := i.property
  have hw := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h)
  omega

include hz in
/-- All deeper steps still embed after completion. -/
theorem injective_map_inclusion_positiveStep :
    Function.Injective (AdicCompletion.map I incl(i,h)) :=
  map_injective_of_pow_smul_top_le_range
    (pow_smul_top_le_range_inclusion_positiveStep ha hs hz i h (width_le i h))
    (Submodule.inclusion_injective _)

include hz in
/-- Recover any deeper step on the original module, including in the
presence of a nonzero common intersection. -/
theorem of_mem_range_map_inclusion_positiveStep_iff (x : P i n) :
    of I _ x ∈ LinearMap.range (AdicCompletion.map I incl(i,h)) ↔ x.val ∈ F i l := by
  have hb := pow_smul_top_le_range_inclusion_positiveStep ha hs hz i h (width_le i h)
  rw [mem_range_map_iff_of_eval_eq hb (eval_of I _ _ x), range_inclusion, mem_comap,
    coe_subtype, mem_positiveStep]

/-- Comparison of the original interval with the quotient of the
completed step by the image of the deeper completed step. -/
def positiveStepCompletionQuotEquiv (hz : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) {n l : ℤ} (h : n ≤ l) :
    (F i n).Subquotient (F i l) ≃ₗ[R]
      AdicCompletion I (P i n) ⧸
        (LinearMap.range (AdicCompletion.map I incl(i,h))).restrictScalars R[X] := by
  let e := subquotientEquivOfEq ((P i l).restrictScalars R) ((P i n).restrictScalars R)
    _ _ (restrictScalars_positiveStep ha hs i l) (restrictScalars_positiveStep ha hs i n)
  exact e.symm.trans (((quotEquivOfEq _ _ (range_inclusion _ _
    (antitone_positiveStep ha hs i h)).symm).trans
      (quotientRangeMapEquiv (pow_smul_top_le_range_inclusion_positiveStep
        ha hs hz i h (width_le i h)))).restrictScalars R)

@[simp] theorem positiveStepCompletionQuotEquiv_mk (x : F i n) :
    positiveStepCompletionQuotEquiv ha hs hz i h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (of I (P i n) ⟨x.val, (mem_positiveStep ha hs).mpr x.property⟩) := by
  let y : P i n := ⟨x.val, (mem_positiveStep ha hs).mpr x.property⟩
  let e := (quotEquivOfEq _ _ (range_inclusion _ _ (antitone_positiveStep ha hs i h)).symm).trans
    (quotientRangeMapEquiv (pow_smul_top_le_range_inclusion_positiveStep
      ha hs hz i h (width_le i h)))
  have he : e (Submodule.Quotient.mk y) = Submodule.Quotient.mk (of I _ y) := by
    rw [LinearEquiv.trans_apply, quotEquivOfEq_mk, quotientRangeMapEquiv_mk]
  exact (congrArg (fun t ↦ e t) (subquotientEquivOfEq_symm_mk _ _ _ _
    (restrictScalars_positiveStep ha hs i l) (restrictScalars_positiveStep ha hs i n) x)).trans he

@[simp] theorem positiveStepCompletionQuotEquiv_symm_mk_of (x : P i n) :
    (positiveStepCompletionQuotEquiv ha hs hz i h).symm (Submodule.Quotient.mk (of I _ x)) =
      Submodule.Quotient.mk (⟨x.val, (mem_positiveStep ha hs).mp x.property⟩ : F i n) :=
  (positiveStepCompletionQuotEquiv ha hs hz i h).symm_apply_eq.mpr
    (positiveStepCompletionQuotEquiv_mk ha hs hz i h ⟨x.val,
      (mem_positiveStep ha hs).mp x.property⟩).symm

end Interval

variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)
    [Finite {i // 0 < b i}] {d : {i // 0 < b i} → ℤ}
    (hD : Function.Surjective (filtrationDiagonal (fun i : {i // 0 < b i} ↦ F i) d))
    (c : {i // 0 < b i} → ℤ) (H : Submodule R[X] M) [Module.Finite R[X] H]
    [Module.Projective R[X] H] (hH : H = ⨅ i, positiveStep ha hs i (c i))

local notation "row(" i ")" => positiveStep ha hs i (c i)

include hz hD in
/-- The diagonal into the completed rows at a cut realizes the power
series extension of the simultaneous polynomial lattice. -/
theorem isBaseChange_positiveStepCompletion :
    letI := fun i : Pos ↦ powerSeriesModuleAdicCompletion R ↥row(i)
    letI := fun i : Pos ↦ isScalarTower_powerSeriesModuleAdicCompletion R ↥row(i)
    IsBaseChange R⟦X⟧ (LinearMap.pi fun i : Pos ↦ (of I ↥row(i)).comp
      (Submodule.inclusion (show H ≤ row(i) from hH.le.trans (iInf_le _ i)))) := by
  subst H
  apply isBaseChange_powerSeries_pi_of_bijective
  exact bijective_pi_map_of_bijective_reduceModIdeal _ _
    (Subquotient.bijective_pi_reduceModIdeal_inclusion _ z hz.1 (.inr hz.2)
      (surjective_restriction_positiveStep_of_diagonal hz ha hs hD c))

include hz hD hH in
/-- Each row at the chosen cut completes to a finite projective module
over the power series ring, even if it is not finite over polynomials. -/
theorem finite_projective_positiveStepCompletion (i : Pos) :
    letI := powerSeriesModuleAdicCompletion R ↥row(i)
    Module.Finite R⟦X⟧ (AdicCompletion I ↥row(i)) ∧
      Module.Projective R⟦X⟧ (AdicCompletion I ↥row(i)) := by
  subst H
  obtain ⟨hf, hp⟩ := Subquotient.finite_projective_adicCompletion _ z hz.1 (.inr hz.2)
    (surjective_restriction_positiveStep_of_diagonal hz ha hs hD c) i
  exact finite_projective_powerSeriesModuleAdicCompletion R ↥row(i)

end QPainleve
