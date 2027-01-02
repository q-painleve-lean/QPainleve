/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Step
import QPainleve.Algebra.Module.Filtration.Polynomial.Jet.Basic
public import QPainleve.RingTheory.PowerSeries.PolynomialCompletion
public import QPainleve.RingTheory.AdicCompletion.BoundedQuotient
import QPainleve.Order.Int
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Map
import TauCeti.RingTheory.AdicCompletion.Exactness

/-! # Intervals in a completed positive row -/

public noncomputable section

open scoped Pointwise PowerSeries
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

section Shift

attribute [local instance] powerSeriesModuleAdicCompletion

variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x) (i : {i // 0 < b i})

include hz in
/-- Shifting a cut by an integral multiple of the weight preserves
its completed module up to power series linear equivalence. -/
theorem nonempty_completion_positiveStep_add_zsmul (l k : ℤ) :
    Nonempty (AdicCompletion I (P i l) ≃ₗ[R⟦X⟧] AdicCompletion I (P i (l + k • b i))) := by
  have shift (m : ℤ) (t : ℕ) :
      Nonempty (AdicCompletion I (P i m) ≃ₗ[R⟦X⟧] AdicCompletion I (P i (m + t • b i))) := by
    let u := LinearEquiv.ofBijective (LinearMap.lsmul R[X] M (z ^ t))
      (show Function.Bijective (fun x : M ↦ z ^ t • x) by simpa using hz.iterate t)
    have hu : (P i m).map u.toLinearMap = P i (m + t • b i) := by
      change (P i m).map (LinearMap.lsmul R[X] M (z ^ t)) = _
      rw [map_lsmul_eq_smul, X_pow_smul_positiveStep ha hs hz.2]
    have := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i m) ↥(P i (m + t • b i))
    exact ⟨(AdicCompletion.congr I (u.ofSubmodules _ _ hu)).restrictScalars R⟦X⟧⟩
  obtain ⟨t, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [natCast_zsmul]
    exact shift l t
  · rw [neg_smul, natCast_zsmul]
    obtain ⟨u⟩ := shift (l + -(t • b i)) t
    rw [add_assoc, neg_add_cancel, add_zero] at u
    exact ⟨u.symm⟩

include hz in
/-- Shifts by nonnegative multiples of the weight reach arbitrarily deep cuts
while preserving the completed module up to linear equivalence. -/
theorem exists_le_nonempty_completion_positiveStep_add_nsmul (n l : ℤ) :
    ∃ k : ℕ, n ≤ l + k • b i ∧
      Nonempty (AdicCompletion I (P i l) ≃ₗ[R⟦X⟧] AdicCompletion I (P i (l + k • b i))) := by
  refine ⟨(n - l).toNat, Int.le_add_toNat_sub_nsmul l n i.prop, ?_⟩
  rw [← natCast_zsmul]
  exact nonempty_completion_positiveStep_add_zsmul ha hs hz i l _

end Shift

section Interval

variable (i : {i // 0 < b i}) {n l : ℤ} (hl : positiveStep ha hs i l ≤ positiveStep ha hs i n)

/-- All deeper steps still embed after completion. -/
theorem injective_map_inclusion_positiveStep :
    Function.Injective (AdicCompletion.map I (Submodule.inclusion hl)) :=
  map_injective_of_pow_smul_top_le_range
    (pow_smul_top_le_range_inclusion_positiveStep ha hs i hl
      (Int.le_add_toNat_sub_nsmul n l i.property))
    (Submodule.inclusion_injective _)

/-- Recover an included step on the original module, even when the common
intersection is nonzero. The inclusion itself suffices for the membership
test, so the simplifier need not reconstruct an inequality of indices. -/
@[simp↓] theorem of_mem_range_map_inclusion_positiveStep_iff
    (x : P i n) :
    of I _ x ∈ LinearMap.range (AdicCompletion.map I (Submodule.inclusion hl)) ↔ x.val ∈ F i l := by
  have hb := pow_smul_top_le_range_inclusion_positiveStep ha hs i hl
    (Int.le_add_toNat_sub_nsmul n l i.property)
  rw [mem_range_map_iff_of_eval_eq hb (eval_of I _ _ x), range_inclusion, mem_comap,
    coe_subtype, mem_positiveStep]

/-- Kernel of completion on a single cut of the row. The sequence of
cuts obtained by adding whole periods is cofinal among all deeper cuts. -/
theorem of_positiveStep_eq_zero_iff (n : ℤ)
    (hsur : Function.Surjective fun x : M ↦ z • x) (x : P i n) :
    of I _ x = 0 ↔ ∀ l, x.val ∈ F i l := by
  constructor
  · intro hx l
    have hl := antitone_positiveStep ha hs i (le_max_left n l)
    apply ha i i.prop (le_max_right n l)
    rw [← of_mem_range_map_inclusion_positiveStep_iff ha hs i hl, hx]
    exact Submodule.zero_mem _
  · intro hx
    rw [← LinearMap.mem_ker, ker_of_span_singleton, Submodule.mem_iInf]
    intro k
    have hx' := (mem_positiveStep ha hs (i := i)).mpr (hx (n + k • b i))
    rw [← X_pow_smul_positiveStep ha hs hsur] at hx'
    obtain ⟨y, hy, he⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx'
    exact (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨y, hy⟩, mem_top, Subtype.ext he⟩

/-- Comparison of the original interval with the quotient of the
completed step by the image of the deeper completed step. -/
def positiveStepCompletionQuotEquiv (i : Pos) {n l : ℤ} (hl : P i l ≤ P i n) :
    (F i n).Subquotient (F i l) ≃ₗ[R]
      AdicCompletion I (P i n) ⧸
        (LinearMap.range (AdicCompletion.map I (Submodule.inclusion hl))).restrictScalars R[X] := by
  let e := subquotientEquivOfEq ((P i l).restrictScalars R) ((P i n).restrictScalars R)
    _ _ (restrictScalars_positiveStep ha hs i l) (restrictScalars_positiveStep ha hs i n)
  exact e.symm.trans (((quotEquivOfEq _ _ (range_inclusion _ _ hl).symm).trans
      (quotientRangeMapEquiv (pow_smul_top_le_range_inclusion_positiveStep
        ha hs i hl (Int.le_add_toNat_sub_nsmul n l i.property)))).restrictScalars R)

@[simp] theorem positiveStepCompletionQuotEquiv_mk (x : F i n) :
    positiveStepCompletionQuotEquiv ha hs i hl (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (of I (P i n) ⟨x.val, (mem_positiveStep ha hs).mpr x.property⟩) := by
  let y : P i n := ⟨x.val, (mem_positiveStep ha hs).mpr x.property⟩
  let e := (quotEquivOfEq _ _ (range_inclusion _ _ hl).symm).trans
    (quotientRangeMapEquiv (pow_smul_top_le_range_inclusion_positiveStep
      ha hs i hl (Int.le_add_toNat_sub_nsmul n l i.property)))
  have he : e (Submodule.Quotient.mk y) = Submodule.Quotient.mk (of I _ y) := by
    rw [LinearEquiv.trans_apply, quotEquivOfEq_mk, quotientRangeMapEquiv_mk]
  exact (congrArg (fun t ↦ e t) (subquotientEquivOfEq_symm_mk _ _ _ _
    (restrictScalars_positiveStep ha hs i l) (restrictScalars_positiveStep ha hs i n) x)).trans he

@[simp] theorem positiveStepCompletionQuotEquiv_symm_mk_of (x : P i n) :
    (positiveStepCompletionQuotEquiv ha hs i hl).symm (Submodule.Quotient.mk (of I _ x)) =
      Submodule.Quotient.mk (⟨x.val, (mem_positiveStep ha hs).mp x.property⟩ : F i n) :=
  (positiveStepCompletionQuotEquiv ha hs i hl).symm_apply_eq.mpr
    (positiveStepCompletionQuotEquiv_mk ha hs i hl ⟨x.val,
      (mem_positiveStep ha hs).mp x.property⟩).symm

end Interval

/-- After completion the image of the cut a whole number of periods deeper
is exactly the corresponding power of the polynomial variable. -/
theorem range_map_inclusion_positiveStep (hz : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) (k : ℕ) (hl : P i (n + k • b i) ≤ P i n) :
    (LinearMap.range (AdicCompletion.map I (Submodule.inclusion hl))).restrictScalars R[X] =
      z ^ k • (⊤ : Submodule R[X] (AdicCompletion I (P i n))) := by
  have hr : LinearMap.range (Submodule.inclusion hl) =
      LinearMap.range (LinearMap.lsmul R[X] (P i n) (z ^ k)) := by
    rw [range_inclusion, ← TauCeti.comap_subtype_map_lsmul, map_lsmul_eq_smul,
      X_pow_smul_positiveStep ha hs hz]
  rw [range_map_eq_range_map_subtype, hr, ← range_map_eq_range_map_subtype]
  ext x
  simp only [restrictScalars_mem, LinearMap.mem_range, map_lsmul_apply,
    mem_smul_pointwise_iff_exists, mem_top, true_and]

/-- A whole number of periods on the completed row gives the power series
multiple of the entire completion, including non-polynomial elements. -/
theorem range_map_inclusion_positiveStep_powerSeries
    (hsur : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) (k : ℕ) (hl : P i (n + k • b i) ≤ P i n) :
    letI := powerSeriesModuleAdicCompletion R ↥(P i (n + k • b i))
    letI := powerSeriesModuleAdicCompletion R ↥(P i n)
    letI := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i (n + k • b i)) ↥(P i n)
    LinearMap.range ((AdicCompletion.map I (Submodule.inclusion hl)).restrictScalars R⟦X⟧) =
      (PowerSeries.X : R⟦X⟧) ^ k • (⊤ : Submodule R⟦X⟧ (AdicCompletion I (P i n))) := by
  let := powerSeriesModuleAdicCompletion R ↥(P i (n + k • b i))
  let := powerSeriesModuleAdicCompletion R ↥(P i n)
  have := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i (n + k • b i)) ↥(P i n)
  have := isScalarTower_powerSeriesModuleAdicCompletion R ↥(P i n)
  ext x
  have he := SetLike.ext_iff.mp (range_map_inclusion_positiveStep ha hs hsur i n k hl) x
  have hsm (y : AdicCompletion I (P i n)) : (PowerSeries.X : R⟦X⟧) ^ k • y = z ^ k • y := by
    rw [← algebraMap_smul R⟦X⟧ (z ^ k), map_pow]
    rw [show algebraMap R[X] R⟦X⟧ z = PowerSeries.X from Polynomial.coe_X]
  simpa only [restrictScalars_mem, LinearMap.mem_range, LinearMap.restrictScalars_apply,
    mem_smul_pointwise_iff_exists, mem_top, true_and, hsm] using he

/-- The first period of a row controls finite projectivity of its completion. -/
theorem finite_projective_positiveStepCompletion (hz : Function.Bijective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ)
    [Module.Finite R ((F i n).Subquotient (F i (n + b i)))]
    [Module.Projective R ((F i n).Subquotient (F i (n + b i)))] :
    letI := powerSeriesModuleAdicCompletion R ↥(P i n)
    Module.Finite R⟦X⟧ (AdicCompletion I ↥(P i n)) ∧
      Module.Projective R⟦X⟧ (AdicCompletion I ↥(P i n)) := by
  have e := positiveStepQuotEquiv ha hs hz.2 i n 1
  rw [pow_one, one_smul] at e
  have := Module.Finite.equiv e.symm
  have := Module.Projective.of_equiv e.symm
  exact finite_projective_powerSeriesModuleAdicCompletion_of_subquotient R M _
    (fun _ _ h ↦ Subtype.ext (hz.1 (congrArg Subtype.val h)))

end QPainleve
