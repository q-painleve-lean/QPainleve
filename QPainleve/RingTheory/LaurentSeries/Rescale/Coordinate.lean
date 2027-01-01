/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Rescale.Lattice
import QPainleve.Algebra.Module.Submodule.Pointwise

/-! # The coordinate automorphism of a Laurent series module -/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open LinearEquiv

namespace TauCeti.LaurentSeries

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R⸨X⸩ M] [IsScalarTower R R⸨X⸩ M]

/-- Multiplication by the formal coordinate on the punctured module,
viewed over the coefficient ring. -/
def coordinate (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R⸨X⸩ M] [IsScalarTower R R⸨X⸩ M] : M ≃ₗ[R] M :=
  DistribMulAction.toModuleAut R M (unitX : R⸨X⸩ˣ)

@[simp] theorem coordinate_zpow_apply (k : ℤ) (x : M) :
    (coordinate R M ^ k) x = (unitX : R⸨X⸩ˣ) ^ k • x :=
  LinearEquiv.congr_fun
    (map_zpow (DistribMulAction.toModuleAut R M) (unitX : R⸨X⸩ˣ) k).symm x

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

@[simp] theorem coordinate_apply (x : M) : coordinate R M x = (PowerSeries.X : R⟦X⟧) • x := by
  change (↑(unitX : R⸨X⸩ˣ) : R⸨X⸩) • x = _
  rw [← IsScalarTower.algebraMap_smul R⸨X⸩ (PowerSeries.X : R⟦X⟧),
    LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X, val_unitX]

/-- Translating a power series submodule by the coordinate agrees with
multiplication by the variable before restricting scalars. -/
@[simp] theorem coordinate_smul_restrictScalars [IsScalarTower R R⟦X⟧ M]
    (U : Submodule R⟦X⟧ M) :
    coordinate R M • U.restrictScalars R = ((PowerSeries.X : R⟦X⟧) • U).restrictScalars R :=
  Submodule.smul_restrictScalars_of_forall (coordinate R M) (PowerSeries.X : R⟦X⟧)
    coordinate_apply U

end TauCeti.LaurentSeries
