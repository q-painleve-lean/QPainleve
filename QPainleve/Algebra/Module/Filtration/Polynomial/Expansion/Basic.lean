/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Polynomial.Punctured
public import QPainleve.Algebra.Module.Filtration.Localization
import QPainleve.Order.Int

/-!
# Expanding a single exhaustive row on the punctured formal disc

Choose an integral cut and complete the corresponding polynomial step.
Localizing the completion at the coordinate gives the target of an
expansion of the whole module. No separatedness is imposed, and the
construction does not require simultaneous approximation at other rows.
-/

public noncomputable section

open scoped TensorProduct PowerSeries LaurentSeries Pointwise
open Polynomial AdicCompletion Submodule

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion
  Polynomial.isScalarTower_powerSeriesModuleAdicCompletion
  QPainleve.isScalarTower_puncturedCompletion

namespace QPainleve

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)
    (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x) (i : {i // 0 < b i})
    (hex : ⨆ n, F i n = ⊤) (n : ℤ)

local notation "z" => (X : R[X])
local notation "I" => Ideal.span (singleton z : Set R[X])
local notation "P" => positiveStep ha hs i
local notation "V(" l ")" => puncturedCompletion R ↥(P l)

/-- Expansion in the local coordinate for a row of positive weight. -/
def positiveStepExpansion : M →ₗ[R] V(n) :=
  let := isLocalizedModule_positiveStep ha hs hz i hex n
  (P n).subtype.puncturedExpansion.restrictScalars R

local notation "j" => positiveStepExpansion ha hs hz i hex n

/-- The base-linear expansion is the restriction of the polynomial-linear
punctured expansion for the inclusion of the selected step. -/
theorem positiveStepExpansion_eq_restrictScalars :
    letI := isLocalizedModule_positiveStep ha hs hz i hex n
    j = (P n).subtype.puncturedExpansion.restrictScalars R := by
  rfl

@[simp] theorem positiveStepExpansion_apply (x : P n) :
    j x.val = 1 ⊗ₜ[R⟦X⟧] of I _ x := by
  let := isLocalizedModule_positiveStep ha hs hz i hex n
  rw [positiveStepExpansion_eq_restrictScalars, LinearMap.restrictScalars_apply]
  exact LinearMap.puncturedExpansion_apply (P n).subtype x

/-- The expansion intertwines the coordinate action. -/
@[simp] theorem positiveStepExpansion_X_smul (x : M) :
    j (z • x) = (PowerSeries.X : R⟦X⟧) • j x := by
  let := isLocalizedModule_positiveStep ha hs hz i hex n
  rw [positiveStepExpansion_eq_restrictScalars]
  have hx := map_smul (P n).subtype.puncturedExpansion z x
  rwa [← IsScalarTower.algebraMap_smul R⟦X⟧ z ((P n).subtype.puncturedExpansion x),
    show algebraMap R[X] R⟦X⟧ z = PowerSeries.X from coe_X] at hx

open TauCeti.LaurentSeries in
/-- The expansion intertwines the polynomial coordinate action with `unitX`. -/
theorem positiveStepExpansion_X_smul_eq_unitX_smul (x : M) :
    j (z • x) = (unitX : R⸨X⸩ˣ) • j x := by
  rw [positiveStepExpansion_X_smul, Units.smul_def, ← algebraMap_isUnit_X_unit_eq_unitX,
    IsUnit.unit_spec, IsScalarTower.algebraMap_smul]

open TauCeti.LaurentSeries in
/-- The expansion image is stable under the local coordinate in both directions. -/
theorem unitX_smul_range_positiveStepExpansion :
    (unitX : R⸨X⸩ˣ) • Set.range j = Set.range j := by
  rw [← Set.range_smul, ← funext (positiveStepExpansion_X_smul_eq_unitX_smul ha hs hz i hex n)]
  exact hz.2.range_comp j

/-- At every choice of cut the kernel is the intersection of the row. -/
theorem ker_positiveStepExpansion :
    LinearMap.ker j = ⨅ l, F i l := by
  let := isLocalizedModule_positiveStep ha hs hz i hex n
  rw [positiveStepExpansion_eq_restrictScalars, LinearMap.ker_restrictScalars,
    LinearMap.ker_puncturedExpansion _
      (injective_mk_one_puncturedCompletion (IsSMulRegular.submodule (P n) z hz.1)),
    Submodule.map_iInf _ (Submodule.subtype_injective _), restrictScalars_iInf]
  simp only [Submodule.map_pointwise_smul, Submodule.map_top, range_subtype,
    Ideal.span_singleton_pow, ideal_span_singleton_smul, X_pow_smul_positiveStep ha hs hz.2,
    restrictScalars_positiveStep]
  exact OrderDual.toDual.injective
    ((ha i i.prop).dual_right.iSup_comp_eq (s := fun k : ℕ ↦ n + k • b i)
      fun l ↦ ⟨(l - n).toNat, Int.le_add_toNat_sub_nsmul n l i.prop⟩)

/-- A row with finite completion spans its punctured factor. -/
theorem span_range_positiveStepExpansion
    [Module.Finite R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i n))] :
    span R⸨X⸩ (Set.range j) = ⊤ := by
  let := isLocalizedModule_positiveStep ha hs hz i hex n
  rw [positiveStepExpansion_eq_restrictScalars]
  exact LinearMap.span_range_puncturedExpansion (P n).subtype

/-- The selected integral cut is the preimage of the completed model
without any finiteness hypothesis. -/
@[simp↓] theorem positiveStepExpansion_mem_range_iff (x : M) :
    j x ∈ LinearMap.range (TensorProduct.mk R⟦X⟧ R⸨X⸩ (AdicCompletion I (P n)) 1) ↔
      x ∈ F i n := by
  let := isLocalizedModule_positiveStep ha hs hz i hex n
  have h := SetLike.ext_iff.mp (LinearMap.comap_range_puncturedExpansion (P n).subtype) x
  rw [range_subtype, mem_positiveStep] at h
  rw [positiveStepExpansion_eq_restrictScalars]
  exact h

/-- The integral sections generate the corresponding completed lattice. -/
theorem span_image_positiveStepExpansion
    [Module.Finite R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i n))] :
    span R⟦X⟧ (j '' (F i n : Set M)) =
      LinearMap.range (TensorProduct.mk R⟦X⟧ R⸨X⸩ (AdicCompletion I (P n)) 1) := by
  let := isLocalizedModule_positiveStep ha hs hz i hex n
  have h := LinearMap.span_image_range_puncturedExpansion (P n).subtype
  rw [← LinearMap.coe_range, range_subtype] at h
  rw [positiveStepExpansion_eq_restrictScalars, ← restrictScalars_positiveStep ha hs i n]
  exact h

end QPainleve
