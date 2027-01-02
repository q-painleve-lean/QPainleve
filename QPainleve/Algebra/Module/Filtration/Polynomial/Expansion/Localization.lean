/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Expansion.Span
import QPainleve.Algebra.Module.LocalizedModule.BaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.LinearAlgebra.Pi.Map

/-!
# Puncturing a simultaneous completion

The separate expansions out of a module with invertible coordinate
combine to a scalar extension whenever the simultaneous chart splits
on completion. The individual rows need not be finitely generated
over the polynomial ring.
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

variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)
    (i : {i // 0 < b i}) (hex : ⨆ l, F i l = ⊤)
    (n : ℤ) {V : Type*} [AddCommGroup V] [Module R[X] V] [Module R⟦X⟧ V]
    [IsScalarTower R[X] R⟦X⟧ V]
    (j : AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i n) →ₗ[R⟦X⟧] V)
    (hv : Function.Bijective fun v : V ↦ (X : R[X]) • v)

/-- Expand using the completion of a single cut. The target may be
any module in which the coordinate acts invertibly. -/
def positiveStepExpansion : M →ₗ[R[X]] V := by
  have := isLocalizedModule_positiveStep ha hs i n hex hz
  exact IsLocalizedModule.lift (Submonoid.powers z) (P i n).subtype
    ((j.restrictScalars R[X]).comp (of I _)) hv.isLocalizedModule_id_powers.map_units

local notation "E" => positiveStepExpansion ha hs hz i hex n j hv

theorem positiveStepExpansion_comp_subtype :
    (E).comp (P i n).subtype = (j.restrictScalars R[X]).comp (of I _) := by
  have := isLocalizedModule_positiveStep ha hs i n hex hz
  exact IsLocalizedModule.lift_comp (Submonoid.powers z) (P i n).subtype _ _

@[simp] theorem positiveStepExpansion_apply_coe (x : P i n) :
    E x.val = j (of I _ x) := by
  have := isLocalizedModule_positiveStep ha hs i n hex hz
  exact IsLocalizedModule.lift_apply (Submonoid.powers z) (P i n).subtype _ _ x

/-- The restriction to the chosen cut determines the expansion uniquely. -/
theorem eq_positiveStepExpansion {f : M →ₗ[R[X]] V}
    (hf : ∀ x : P i n, f x.val = j (of I _ x)) : f = E := by
  have := isLocalizedModule_positiveStep ha hs i n hex hz
  exact (IsLocalizedModule.lift_unique (Submonoid.powers z) (P i n).subtype
    ((j.restrictScalars R[X]).comp (of I _)) _ f (LinearMap.ext hf)).symm

/-- An injective realization of the completion kills exactly the intersection of the row. -/
theorem ker_positiveStepExpansion (hj : Function.Injective j) :
    LinearMap.ker (E) = ⨅ l, P i l :=
  ker_eq_iInf_positiveStep ha hs i hex (j.restrictScalars R[X]) hj
    (positiveStepExpansion_comp_subtype ha hs hz i hex n j hv) hz.2

/-- Preimages of the power series spans of the expansions recover every
cut, also those strictly larger than the one used for completion. -/
@[simp↓] theorem positiveStepExpansion_mem_span_image_iff (hj : Function.Injective j)
    (l : ℤ) (x : M) :
    E x ∈ span R⟦X⟧ (E '' (F i l : Set M)) ↔ x ∈ F i l :=
  mem_span_image_positiveStep_iff ha hs i hj
    (positiveStepExpansion_comp_subtype ha hs hz i hex n j hv) hex l x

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
theorem span_image_pi_positiveStepExpansion
    (e : ∀ i, M →ₗ[R[X]] V i)
    (he : ∀ i, (e i).comp (positiveStep ha hs i (c i)).subtype =
      ((j i).restrictScalars R[X]).comp (of I _))
    (h : span R⟦X⟧ (Set.range (LinearMap.pi fun i : Pos ↦
      (of I ↥row(i)).comp toRow(i))) = ⊤) :
    span R⟦X⟧ ((LinearMap.pi e) '' (H : Set M)) =
      Submodule.pi Set.univ (fun i ↦ LinearMap.range (j i)) := by
  let f := LinearMap.pi fun i : Pos ↦ (of I ↥row(i)).comp toRow(i)
  have hcomp : (LinearMap.pi e) '' (H : Set M) = LinearMap.piMap j '' Set.range f := by
    rw [← Set.range_comp, ← show Set.range H.subtype = (H : Set M) by
      rw [← LinearMap.coe_range, Submodule.range_subtype], ← Set.range_comp]
    congr 1
    ext x i
    exact LinearMap.congr_fun (he i) (toRow(i) x)
  rw [hcomp, ← Submodule.map_span, show span R⟦X⟧ (Set.range f) = ⊤ from h, Submodule.map_top,
    LinearMap.range_piMap]

include hH in
/-- The simultaneous span is the product of the individual cut spans,
even when the index set is infinite. -/
theorem span_image_pi_positiveStepExpansion_eq_pi_span
    (e : ∀ i, M →ₗ[R[X]] V i)
    (he : ∀ i, (e i).comp (positiveStep ha hs i (c i)).subtype =
      ((j i).restrictScalars R[X]).comp (of I _))
    (h : span R⟦X⟧ (Set.range (LinearMap.pi fun i : Pos ↦
      (of I ↥row(i)).comp toRow(i))) = ⊤) :
    span R⟦X⟧ ((LinearMap.pi e) '' (H : Set M)) =
      Submodule.pi Set.univ (fun i ↦ span R⟦X⟧ (e i '' (F i (c i) : Set M))) := by
  have hspl := span_image_pi_positiveStepExpansion ha hs c j hH e he h
  refine le_antisymm (span_le.mpr ?_) (le_trans ?_ hspl.ge)
  · rintro _ ⟨x, hx, rfl⟩ i _
    exact subset_span ⟨x, (mem_positiveStep ha hs).mp ((hH.trans (iInf_le _ i)) hx), rfl⟩
  · intro y hy i _
    refine span_le.mpr ?_ (hy i (Set.mem_univ _))
    rintro _ ⟨x, hx, rfl⟩
    let u : row(i) := ⟨x, (mem_positiveStep ha hs).mpr hx⟩
    exact ⟨of I _ u, (LinearMap.congr_fun (he i) u).symm⟩

end Span

variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)
    [Finite {i // 0 < b i}] (hex : ∀ i : {i // 0 < b i}, ⨆ l, F i l = ⊤)
    (c : {i // 0 < b i} → ℤ)
    {V : {i // 0 < b i} → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R[X] (V i)]
    [∀ i, Module R⟦X⟧ (V i)] [∀ i, IsScalarTower R[X] R⟦X⟧ (V i)]
    (j : ∀ i, AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i (c i)) →ₗ[R⟦X⟧] V i)
    (K : Type*) [CommRing K] [Algebra R[X] K] [Algebra R⟦X⟧ K] [IsScalarTower R[X] R⟦X⟧ K]
    [∀ i, Module K (V i)] [∀ i, IsScalarTower R⟦X⟧ K (V i)]
    [∀ i, IsScalarTower R[X] K (V i)]
    {H : Submodule R[X] M} (hH : H = ⨅ i, positiveStep ha hs i (c i))
    (hK : IsUnit (algebraMap R[X] K X)) (hj : ∀ i, IsBaseChange K (j i))

local notation "row(" i ")" => P i (c i)
local notation "toRow(" i ")" => Submodule.inclusion
  (le_trans (Eq.le hH) (iInf_le (fun l : Pos ↦ row(l)) i))

include hH hK hj in
/-- Puncturing the split polynomial chart gives the simultaneous expansion
as a scalar extension over any algebra inverting the coordinate. -/
theorem isBaseChange_pi_positiveStepExpansion
    (h : IsBaseChange R⟦X⟧ (LinearMap.pi fun i : Pos ↦ (of I ↥row(i)).comp toRow(i))) :
    IsBaseChange K (LinearMap.pi fun i ↦
      positiveStepExpansion ha hs hz i (hex i) (c i) (j i)
        (by simpa only [algebraMap_smul] using hK.smul_bijective (β := V i))) := by
  have hloc : IsLocalizedModule (Submonoid.powers z) H.subtype := by
    subst H
    exact isLocalizedModule_iInf_positiveStep ha hs hz hex c
  have hu : ∀ a : Submonoid.powers z, IsUnit (algebraMap R[X] K a) := by
    rintro ⟨_, k, rfl⟩
    change IsUnit (algebraMap R[X] K (z ^ k))
    rw [map_pow]
    exact hK.pow _
  rw [← IsBaseChange.comp_iff_of_isLocalizedModule _ H.subtype _ hu]
  convert h.comp (IsBaseChange.pi j hj) using 1
  ext x i
  exact LinearMap.congr_fun (positiveStepExpansion_comp_subtype ha hs hz i (hex i) (c i) (j i)
    (by simpa only [algebraMap_smul] using hK.smul_bijective (β := V i))) (toRow(i) x)

end QPainleve
