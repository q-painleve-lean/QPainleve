/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Rescale.Lattice

/-! # The coordinate automorphism of a Laurent series module -/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open LinearEquiv TauCeti.LaurentSeries

namespace QPainleve.LaurentSeries

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R⸨X⸩ M] [IsScalarTower R R⸨X⸩ M]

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

theorem coordinate_apply_eq_X_smul (x : M) : coordinate R M x = (PowerSeries.X : R⟦X⟧) • x := by
  change (↑(unitX : R⸨X⸩ˣ) : R⸨X⸩) • x = _
  rw [← IsScalarTower.algebraMap_smul R⸨X⸩ (PowerSeries.X : R⟦X⟧),
    LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X, val_unitX]

/-- A power series linear map on punctured modules commutes with the
coordinate operator on the underlying coefficient modules. -/
theorem _root_.LinearMap.map_laurentSeries_coordinate
    {N : Type*} [AddCommMonoid N] [Module R N] [Module R⟦X⟧ N] [Module R⸨X⸩ N]
    [IsScalarTower R R⸨X⸩ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    (f : M →ₗ[R⟦X⟧] N) (x : M) : f (coordinate R M x) = coordinate R N (f x) := by
  rw [coordinate_apply_eq_X_smul, coordinate_apply_eq_X_smul, f.map_smul]

end QPainleve.LaurentSeries
