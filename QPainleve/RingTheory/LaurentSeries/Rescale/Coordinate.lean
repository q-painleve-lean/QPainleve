/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Rescale.Lattice
import QPainleve.RingTheory.LaurentSeries.ScalarTower

/-! # The coordinate automorphism of a Laurent series module -/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open LinearEquiv TauCeti.LaurentSeries

namespace QPainleve.LaurentSeries

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R⸨X⸩ M] [IsScalarTower R R⸨X⸩ M]

/-- Rescaling Laurent series fixes the coefficient ring. -/
@[simp] theorem rescale_algebraMap_coeff (p : Rˣ) (r : R) :
    rescale p (algebraMap R R⸨X⸩ r) = algebraMap R R⸨X⸩ r := by
  rw [TauCeti.LaurentSeries.algebraMap_eq_C, TauCeti.LaurentSeries.rescale_C]

/-- Multiplication by the formal coordinate on the punctured module,
viewed over the coefficient ring. -/
def coordinate (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R⸨X⸩ M] [IsScalarTower R R⸨X⸩ M] : M ≃ₗ[R] M :=
  DistribMulAction.toModuleAut R M (unitX : R⸨X⸩ˣ)

@[simp] theorem coordinate_apply (x : M) :
    coordinate R M x = (unitX : R⸨X⸩ˣ) • x := by rfl

@[simp] theorem coordinate_zpow_apply (k : ℤ) (x : M) :
    (coordinate R M ^ k) x = (unitX : R⸨X⸩ˣ) ^ k • x :=
  LinearEquiv.congr_fun
    (map_zpow (DistribMulAction.toModuleAut R M) (unitX : R⸨X⸩ˣ) k).symm x

@[simp] theorem coordinate_symm_apply (x : M) :
    (coordinate R M).symm x = (unitX : R⸨X⸩ˣ)⁻¹ • x := by
  simpa using coordinate_zpow_apply (R := R) (-1) x

/-- The carrier of a translated submodule is the same translate by the coordinate unit. -/
@[simp↓] theorem coe_coordinate_zpow_smul (k : ℤ) (S : Submodule R M) :
    (↑((coordinate R M ^ k) • S) : Set M) = (unitX : R⸨X⸩ˣ) ^ k • (S : Set M) := by
  change (coordinate R M ^ k) '' (S : Set M) = _
  rw [show ⇑(coordinate R M ^ k) = fun x ↦ (unitX : R⸨X⸩ˣ) ^ k • x from
    funext (coordinate_zpow_apply k), Set.image_smul]

@[simp↓] theorem _root_.Submodule.coe_coordinate_smul (S : Submodule R M) :
    (↑(coordinate R M • S) : Set M) = (unitX : R⸨X⸩ˣ) • (S : Set M) := by
  simpa only [zpow_one] using coe_coordinate_zpow_smul 1 S

theorem _root_.LinearMap.coordinate_smul_range_eq_iff {W : Type*} [AddCommMonoid W] [Module R W]
    (f : W →ₗ[R] M) :
    coordinate R M • f.range = f.range ↔ (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f := by
  rw [← SetLike.coe_set_eq, Submodule.coe_coordinate_smul, LinearMap.coe_range]

/-- Semilinearity for rescaling implies the cyclic commutation relation. -/
theorem mul_coordinate {p : Rˣ} {F : M ≃ₗ[R] M}
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x) :
    F * coordinate R M = smulOfUnit p * coordinate R M * F := by
  ext x
  have he := rescale_val_unitX_zpow p 1
  rw [zpow_one, zpow_one, mul_comm, ← PowerSeries.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply] at he
  change F ((↑(unitX : R⸨X⸩ˣ) : R⸨X⸩) • x) = (p : R) • coordinate R M (F x)
  rw [hF, he, mul_smul, IsScalarTower.algebraMap_smul]
  rfl

variable [Module R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]

theorem coordinate_apply_eq_X_smul (x : M) : coordinate R M x = (PowerSeries.X : R⟦X⟧) • x :=
  (coordinate_apply x).trans (unitX_smul_eq_X_smul x)

end QPainleve.LaurentSeries
