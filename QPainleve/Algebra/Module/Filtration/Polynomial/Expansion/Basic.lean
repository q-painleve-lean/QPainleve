/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Completion
public import QPainleve.RingTheory.LaurentSeries.Polynomial.Punctured
import QPainleve.Algebra.Module.Filtration.Localization
import QPainleve.Order.Int
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.Algebra.Module.Submodule.Pointwise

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

include hz hex in
/-- Each cut of a single exhaustive row localizes to the original module. -/
theorem isLocalizedModule_positiveStep :
    IsLocalizedModule (Submonoid.powers z) (P n).subtype := by
  have := hz.isLocalizedModule_id_powers
  apply IsLocalizedModule.of_linearEquiv (.powers z)
    ((P n).toLocalized₀ (.powers z) LinearMap.id)
    (LinearEquiv.ofTop _ (Submodule.localized₀_eq_top_of_exhaustive (.powers z) LinearMap.id
      (antitone_positiveStep ha hs i) ((iSup_positiveStep_eq_top_iff ha hs i).mpr hex) ?_ n))
  intro k x hx
  exact ⟨⟨z, Submonoid.mem_powers _⟩, antitone_positiveStep ha hs i
    (add_le_add_right (show 1 ≤ b i from i.prop) k)
    ((mem_positiveStep ha hs).mpr ((hs i i.prop k x).mpr ((mem_positiveStep ha hs).mp hx)))⟩

/-- Expansion in the local coordinate for a row of positive weight. -/
@[expose] def positiveStepExpansion : M →ₗ[R] V(n) :=
  let := isLocalizedModule_positiveStep ha hs hz i hex n
  (puncturedExpansion (P n).subtype).restrictScalars R

local notation "j" => positiveStepExpansion ha hs hz i hex n

@[simp] theorem positiveStepExpansion_apply (x : P n) :
    j x.val = 1 ⊗ₜ[R⟦X⟧] of I _ x := by
  let := isLocalizedModule_positiveStep ha hs hz i hex n
  exact puncturedExpansion_apply (P n).subtype x

/-- The expansion intertwines the coordinate action. -/
@[simp] theorem positiveStepExpansion_X_smul (x : M) :
    j (z • x) = (PowerSeries.X : R⟦X⟧) • j x := by
  let := isLocalizedModule_positiveStep ha hs hz i hex n
  have hx := map_smul (puncturedExpansion (P n).subtype) z x
  rwa [← IsScalarTower.algebraMap_smul R⟦X⟧ z (puncturedExpansion (P n).subtype x),
    show algebraMap R[X] R⟦X⟧ z = PowerSeries.X from coe_X] at hx

/-- At every choice of cut the kernel is the intersection of the row. -/
theorem ker_positiveStepExpansion :
    LinearMap.ker j = ⨅ l, F i l := by
  let := isLocalizedModule_positiveStep ha hs hz i hex n
  have hr : IsSMulRegular ↥(P n) z := fun _ _ h ↦ Subtype.ext (hz.1 (congrArg Subtype.val h))
  rw [positiveStepExpansion, LinearMap.ker_restrictScalars, ker_puncturedExpansion _ hr,
    Submodule.map_iInf _ (Submodule.subtype_injective _), restrictScalars_iInf]
  simp only [Submodule.map_pointwise_smul, Submodule.map_top, range_subtype,
    Ideal.span_singleton_pow, ideal_span_singleton_smul, X_pow_smul_positiveStep ha hs hz.2,
    restrictScalars_positiveStep]
  exact le_antisymm (le_iInf fun l ↦ iInf_le_of_le (l - n).toNat
    (ha i i.prop (Int.le_add_toNat_sub_nsmul n l i.prop)))
    (le_iInf fun _ ↦ iInf_le _ _)

/-- A row with finite completion spans its punctured factor. -/
theorem span_range_positiveStepExpansion
    [Module.Finite R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i n))] :
    span R⸨X⸩ (Set.range j) = ⊤ := by
  let := isLocalizedModule_positiveStep ha hs hz i hex n
  exact span_range_puncturedExpansion (P n).subtype

/-- The selected integral cut is the preimage of the completed model
without any finiteness hypothesis. -/
@[simp↓] theorem positiveStepExpansion_mem_range_iff (x : M) :
    j x ∈ LinearMap.range (TensorProduct.mk R⟦X⟧ R⸨X⸩ (AdicCompletion I (P n)) 1) ↔
      x ∈ F i n := by
  let := isLocalizedModule_positiveStep ha hs hz i hex n
  have h := SetLike.ext_iff.mp (comap_range_puncturedExpansion (P n).subtype) x
  rw [range_subtype, mem_positiveStep] at h
  exact h

/-- The integral sections generate the corresponding completed lattice. -/
theorem span_image_positiveStepExpansion
    [Module.Finite R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i n))] :
    span R⟦X⟧ (j '' (F i n : Set M)) =
      LinearMap.range (TensorProduct.mk R⟦X⟧ R⸨X⸩ (AdicCompletion I (P n)) 1) := by
  let := isLocalizedModule_positiveStep ha hs hz i hex n
  have h := span_image_range_puncturedExpansion (P n).subtype
  rw [← LinearMap.coe_range, range_subtype] at h
  rw [← restrictScalars_positiveStep ha hs i n]
  exact h

end QPainleve
