/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Expansion.Basic
import QPainleve.Order.Int
import QPainleve.RingTheory.AdicCompletion.Span
import TauCeti.RingTheory.PowerSeries.Jacobson

/-!
# Recovering a row by membership in power series spans

Complete one cut and embed the result in a power series module. Any
expansion extending this inclusion recovers all steps, including steps
outside the completed cut. Both the vector and the step can be moved
into that cut by the same power of the coordinate.
-/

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
local notation "P" => positiveStep ha hs

attribute [local instance] powerSeriesModuleAdicCompletion
  isScalarTower_powerSeriesModuleAdicCompletion

variable (i : {i // 0 < b i}) {n : ℤ}
    {W : Type*} [AddCommGroup W] [Module R[X] W] [Module R⟦X⟧ W]
    [IsScalarTower R[X] R⟦X⟧ W]
    {j : AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i n) →ₗ[R⟦X⟧] W}
    {e : M →ₗ[R[X]] W}
    (hj : Function.Injective j)
    (he : e.comp (positiveStep ha hs i n).subtype =
      (j.restrictScalars R[X]).comp (of (Ideal.span {(X : R[X])}) _))

local notation "L(" l ")" => span R⟦X⟧ (e '' (F i l : Set M))

include he in
/-- The power series span of any included step lies in the image of
the corresponding inclusion of completed modules. -/
theorem span_image_le_range_map_inclusion_positiveStep {l : ℤ} (hl : P i l ≤ P i n) :
    letI := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i l) ↥(P i n)
    L(l) ≤ LinearMap.range
      (j.comp ((AdicCompletion.map I (Submodule.inclusion hl)).restrictScalars R⟦X⟧)) := by
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i l) ↥(P i n)
  apply span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  let y : P i l := ⟨x, (mem_positiveStep ha hs).mpr hx⟩
  refine ⟨of I _ y, ?_⟩
  rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AdicCompletion.map_of]
  exact (LinearMap.congr_fun he (Submodule.inclusion hl y)).symm

include he in
/-- When the completed row is finite, the original step spans its
whole image in the punctured module. -/
theorem span_image_positiveStep_eq_range
    [Module.Finite R⟦X⟧ (AdicCompletion I (P i n))] :
    L(n) = LinearMap.range j := by
  have hjac : (I).map (algebraMap R[X] R⟦X⟧) ≤ Ring.jacobson R⟦X⟧ := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    exact PowerSeries.mem_jacobson_iff.mpr (by simp [show algebraMap R[X] R⟦X⟧ z =
      PowerSeries.X from Polynomial.coe_X])
  have him : e '' (F i n : Set M) = j '' Set.range (of I (P i n)) := by
    rw [← Set.range_comp]
    have hc : j ∘ of I (P i n) = e ∘ (P i n).subtype :=
      funext fun x ↦ (LinearMap.congr_fun he x).symm
    rw [hc, Set.range_comp, ← LinearMap.coe_range, Submodule.range_subtype]
    rw [← restrictScalars_positiveStep ha hs i n]
    rfl
  rw [him, ← Submodule.map_span, span_range_of_eq_top_of_le_jacobson _ _
      (fg_span_singleton z) hjac,
    Submodule.map_top]

include he in
/-- The submodule spanned by a deeper step is the image of its own
completion. This identifies intermediate steps as well as full periods. -/
theorem span_image_positiveStep_eq_range_map_inclusion {l : ℤ} (hl : P i l ≤ P i n)
    [Module.Finite R⟦X⟧ (AdicCompletion I (P i l))] :
    letI := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i l) ↥(P i n)
    L(l) = LinearMap.range
      (j.comp ((AdicCompletion.map I (Submodule.inclusion hl)).restrictScalars R⟦X⟧)) := by
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i l) ↥(P i n)
  apply span_image_positiveStep_eq_range ha hs i
  ext x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AdicCompletion.map_of]
  exact LinearMap.congr_fun he (Submodule.inclusion hl x)

include he hj in
/-- On the given cut the expansion tests membership in every included
step by its power series span. -/
theorem mem_span_image_iff_of_mem_positiveStep {l : ℤ} (hl : P i l ≤ P i n)
    (x : P i n) : e x.val ∈ L(l) ↔ x.val ∈ F i l := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := span_image_le_range_map_inclusion_positiveStep ha hs i he hl hx
    rw [← of_mem_range_map_inclusion_positiveStep_iff ha hs i hl]
    exact ⟨y, hj (hy.trans (LinearMap.congr_fun he x))⟩
  · exact fun hx ↦ subset_span (Set.mem_image_of_mem e hx)

include ha hs in
/-- Multiplication by a coordinate power carries the power series span
of a step into that of the corresponding translated step. -/
private theorem pow_smul_mem_span_image_positiveStep {l : ℤ} {y : W} (hy : y ∈ L(l)) (k : ℕ) :
    z ^ k • y ∈ L(l + k • b i) := by
  refine Submodule.mapsTo_span (f := DistribSMul.toLinearMap R⟦X⟧ W (z ^ k)) ?_ hy
  rintro _ ⟨x, hx, rfl⟩
  rw [DistribSMul.toLinearMap_apply, ← map_smul]
  exact Set.mem_image_of_mem e ((mem_positiveStep ha hs).mp
    ((X_pow_smul_mem_positiveStep_iff ha hs i l k x).mpr ((mem_positiveStep ha hs).mpr hx)))

include he hj in
/-- The power series spans recover the entire original row by preimage.
The statement needs neither separation nor finite generation. -/
theorem mem_span_image_positiveStep_iff (hex : ⨆ l, F i l = ⊤)
    (l : ℤ) (x : M) : e x ∈ L(l) ↔ x ∈ F i l := by
  refine ⟨fun hx ↦ ?_, fun h ↦ subset_span (Set.mem_image_of_mem e h)⟩
  obtain ⟨t, ht⟩ := (mem_iSup_of_directed _ (ha i i.prop).directed_le (x := x)).mp
    (by rw [hex]; exact mem_top)
  let k := (n - min t l).toNat
  have hk : n ≤ min t l + k • b i := Int.le_add_toNat_sub_nsmul _ _ i.prop
  have hu : z ^ k • x ∈ P i n := antitone_positiveStep ha hs i
    (hk.trans (add_le_add_left (min_le_left t l) _))
    ((X_pow_smul_mem_positiveStep_iff ha hs i t k x).mpr ((mem_positiveStep ha hs).mpr ht))
  have hl := antitone_positiveStep ha hs i (hk.trans (add_le_add_left (min_le_right t l) _))
  have hv := pow_smul_mem_span_image_positiveStep ha hs i hx k
  rw [← map_smul] at hv
  rw [← mem_positiveStep ha hs (i := i), ← X_pow_smul_mem_positiveStep_iff ha hs i l k,
    mem_positiveStep]
  exact (mem_span_image_iff_of_mem_positiveStep ha hs i hj he hl ⟨_, hu⟩).mp hv

end QPainleve
