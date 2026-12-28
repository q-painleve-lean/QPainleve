/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Translating a lattice under a rescaled operator

A single period equality implies the corresponding equality on every
translate of the lattice. The scalar discrepancy is a power series unit,
including at negative stages.
-/

public section

open scoped LaurentSeries PowerSeries Pointwise
open HahnSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommSemiring R]

/-- Rescaling the variable to a signed power introduces a constant unit. -/
theorem rescale_val_unitX_zpow (p : Rˣ) (i : ℤ) :
    rescale p (↑(unitX ^ i : R⸨X⸩ˣ) : R⸨X⸩) =
      (↑(unitX ^ i : R⸨X⸩ˣ) : R⸨X⸩) *
        algebraMap R⟦X⟧ R⸨X⸩ (PowerSeries.C (p ^ i : Rˣ).val) := by
  rw [val_unitX_zpow, rescale_single, LaurentSeries.coe_algebraMap, ofPowerSeries_C,
    C_apply, single_mul_single, add_zero, one_mul, mul_one]

variable {M : Type*} [AddCommMonoid M] [Module R⸨X⸩ M] {F : M → M} {p : Rˣ}
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x)

include hF

variable [Module R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]

/-- Once a period translates the starting lattice, it translates the
entire lattice chain by the same amount. -/
theorem image_iterate_unitX_zpow {P : Submodule R⟦X⟧ M} {m : ℕ} {a : ℤ}
    (hp : F^[m] '' (P : Set M) = ↑((unitX : R⸨X⸩ˣ) ^ a • P)) (i : ℤ) :
    F^[m] '' (↑((unitX : R⸨X⸩ˣ) ^ i • P) : Set M) =
      ↑((unitX : R⸨X⸩ˣ) ^ (i + a) • P) := by
  let z := (unitX : R⸨X⸩ˣ)
  let d : R⟦X⟧ := PowerSeries.C (((p ^ m) ^ i : Rˣ).val)
  have he (x : M) : F^[m] (z ^ i • x) = z ^ i • d • F^[m] x := by
    rw [Units.smul_def, TauCeti.iterate_smul_of_equivariant hF, ← AlgEquiv.coe_pow,
      ← map_pow, rescale_val_unitX_zpow, mul_smul, algebraMap_smul]
    rfl
  have hd : d • (z ^ a • P) = z ^ a • P :=
    Submodule.smul_eq_self_of_isUnit (((p ^ m) ^ i : Rˣ).isUnit.map PowerSeries.C)
  change F^[m] '' (z ^ i • (P : Set M)) = z ^ (i + a) • (P : Set M)
  rw [← Set.image_smul, Set.image_comm (g' := fun x ↦ z ^ i • d • x)
    (f' := F^[m]) he, hp, zpow_add, mul_smul]
  rw [← Set.image_image (fun x : M ↦ z ^ i • x) (fun x ↦ d • x), Set.image_smul]
  exact congrArg (fun T : Submodule R⟦X⟧ M ↦ z ^ i • (T : Set M)) hd

end TauCeti.LaurentSeries
