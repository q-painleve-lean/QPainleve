/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Completion
import QPainleve.RingTheory.AdicCompletion.Span
import TauCeti.LinearAlgebra.Pi.Map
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
local notation "Pos" => {i // 0 < b i}
local notation "P" => positiveStep ha hs

attribute [local instance] powerSeriesModuleAdicCompletion
  isScalarTower_powerSeriesModuleAdicCompletion

section Single

variable (i : {i // 0 < b i}) {n : ℤ}
    {W : Type*} [AddCommMonoid W] [Module R[X] W]
    {e : M →ₗ[R[X]] W}

/-- The image of the completed step is the image of the canonical completion map. -/
theorem image_positiveStep_eq_image_range_of_comp_subtype
    {j : AdicCompletion I (P i n) →ₗ[R[X]] W}
    (he : e.comp (P i n).subtype = j.comp (of I _)) :
    e '' (F i n : Set M) = j '' Set.range (of I (P i n)) := by
  have hrow : (F i n : Set M) = (P i n : Set M) :=
    Set.ext fun _ ↦ (mem_positiveStep ha hs).symm
  rw [hrow, Set.image_eq_range, ← Set.range_comp]
  exact congrArg Set.range (funext fun x ↦ LinearMap.congr_fun he x)

variable [Module R⟦X⟧ W]
    [IsScalarTower R[X] R⟦X⟧ W]
    {j : AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i n) →ₗ[R⟦X⟧] W}
    (hj : Function.Injective j)
    (he : e.comp (positiveStep ha hs i n).subtype =
      (j.restrictScalars R[X]).comp (of (Ideal.span {(X : R[X])}) _))

local notation "L(" l ")" => span R⟦X⟧ (e '' (F i l : Set M))

include he in
private theorem comp_subtype_map_inclusion {l : ℤ} (hl : P i l ≤ P i n) :
    letI := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i l) ↥(P i n)
    e.comp (P i l).subtype =
      ((j.comp ((AdicCompletion.map I (Submodule.inclusion hl)).restrictScalars
        R⟦X⟧)).restrictScalars R[X]).comp (of I _) := by
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i l) ↥(P i n)
  ext x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AdicCompletion.map_of]
  exact LinearMap.congr_fun he (Submodule.inclusion hl x)

include he in
/-- The power series span of any included step lies in the image of
the corresponding inclusion of completed modules. -/
theorem span_image_le_range_map_inclusion_positiveStep {l : ℤ} (hl : P i l ≤ P i n) :
    letI := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i l) ↥(P i n)
    L(l) ≤ LinearMap.range
      (j.comp ((AdicCompletion.map I (Submodule.inclusion hl)).restrictScalars R⟦X⟧)) := by
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i l) ↥(P i n)
  rw [image_positiveStep_eq_image_range_of_comp_subtype ha hs i
    (comp_subtype_map_inclusion ha hs i he hl)]
  exact span_le.mpr (Set.image_subset_range _ _)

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
  rw [image_positiveStep_eq_image_range_of_comp_subtype ha hs i he, LinearMap.coe_restrictScalars,
    ← Submodule.map_span,
    span_range_of_eq_top_of_le_jacobson _ _ (fg_span_singleton z) hjac, Submodule.map_top]

include he in
/-- The submodule spanned by a deeper step is the image of its own
completion. This identifies intermediate steps as well as full periods. -/
theorem span_image_positiveStep_eq_range_map_inclusion {l : ℤ} (hl : P i l ≤ P i n)
    [Module.Finite R⟦X⟧ (AdicCompletion I (P i l))] :
    letI := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i l) ↥(P i n)
    L(l) = LinearMap.range
      (j.comp ((AdicCompletion.map I (Submodule.inclusion hl)).restrictScalars R⟦X⟧)) := by
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P i l) ↥(P i n)
  exact span_image_positiveStep_eq_range ha hs i (comp_subtype_map_inclusion ha hs i he hl)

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
  obtain ⟨k, hu, hk⟩ := exists_X_pow_smul_mem_positiveStep ha hs i hex n l x
  have hl := antitone_positiveStep ha hs i hk
  have hv := pow_smul_mem_span_image_positiveStep ha hs i hx k
  rw [← map_smul] at hv
  rw [← mem_positiveStep ha hs (i := i), ← X_pow_smul_mem_positiveStep_iff ha hs i l k,
    mem_positiveStep]
  exact (mem_span_image_iff_of_mem_positiveStep ha hs i hj he hl ⟨_, hu⟩).mp hv

end Single

section Span

variable (c : {i // 0 < b i} → ℤ)
    {V : {i // 0 < b i} → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R[X] (V i)]
    [∀ i, Module R⟦X⟧ (V i)] [∀ i, IsScalarTower R[X] R⟦X⟧ (V i)]
    (j : ∀ i, AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i (c i)) →ₗ[R⟦X⟧] V i)
    {H : Submodule R[X] M} (hH : H ≤ ⨅ i, positiveStep ha hs i (c i))

local notation "row(" i ")" => P i (c i)
local notation "toRow(" i ")" => Submodule.inclusion
  (le_trans hH (iInf_le (fun l : Pos ↦ row(l)) i))

include hH in
/-- The expanded simultaneous cut spans the full product of the row
images. The hypothesis on the completed diagonal asks only for generation. -/
theorem span_image_pi_positiveStep_eq_pi_range
    (e : ∀ i, M →ₗ[R[X]] V i)
    (he : ∀ i, (e i).comp (positiveStep ha hs i (c i)).subtype =
      ((j i).restrictScalars R[X]).comp (of I _))
    (h : span R⟦X⟧ (Set.range (LinearMap.pi fun i : Pos ↦
      (of I ↥row(i)).comp toRow(i))) = ⊤) :
    span R⟦X⟧ ((LinearMap.pi e) '' (H : Set M)) =
      Submodule.pi Set.univ (fun i ↦ LinearMap.range (j i)) := by
  let f := LinearMap.pi fun i : Pos ↦ (of I ↥row(i)).comp toRow(i)
  have hcomp : (LinearMap.pi e) '' (H : Set M) = LinearMap.piMap j '' Set.range f := by
    rw [Set.image_eq_range, ← Set.range_comp]
    congr 1
    ext x i
    exact LinearMap.congr_fun (he i) (toRow(i) x)
  rw [hcomp, ← Submodule.map_span, show span R⟦X⟧ (Set.range f) = ⊤ from h, Submodule.map_top,
    LinearMap.range_piMap]

include hH in
/-- The simultaneous span is the product of the individual cut spans,
even when the index set is infinite. -/
theorem span_image_pi_positiveStep_eq_pi_span
    (e : ∀ i, M →ₗ[R[X]] V i)
    (he : ∀ i, (e i).comp (positiveStep ha hs i (c i)).subtype =
      ((j i).restrictScalars R[X]).comp (of I _))
    (h : span R⟦X⟧ (Set.range (LinearMap.pi fun i : Pos ↦
      (of I ↥row(i)).comp toRow(i))) = ⊤) :
    span R⟦X⟧ ((LinearMap.pi e) '' (H : Set M)) =
      Submodule.pi Set.univ (fun i ↦ span R⟦X⟧ (e i '' (F i (c i) : Set M))) := by
  have hspl := span_image_pi_positiveStep_eq_pi_range ha hs c j hH e he h
  refine le_antisymm (span_le.mpr ?_) (le_trans ?_ hspl.ge)
  · rintro _ ⟨x, hx, rfl⟩ i _
    exact subset_span ⟨x, (mem_positiveStep ha hs).mp ((hH.trans (iInf_le _ i)) hx), rfl⟩
  · intro y hy i _
    have hle : span R⟦X⟧ (e i '' (F i (c i) : Set M)) ≤ LinearMap.range (j i) := by
      rw [image_positiveStep_eq_image_range_of_comp_subtype ha hs i (he i)]
      exact span_le.mpr (Set.image_subset_range _ _)
    exact hle (hy i (Set.mem_univ _))

end Span

end QPainleve
