/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.ChartTransport
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Transport of lattices in a completed finite chart

At the marked point `ξ`, write the global coordinate as `ξ + Z` on a module
over `R⟦Z⟧` mapped into the ambient space of transport.
Every lattice is stable under multiplication by this coordinate. The
new chart therefore transports it to exactly the same submodule, and the same holds
for its full filtration by powers of `Z`. No boundedness of the step or of the
coefficient ring is required.
-/

public section

open scoped Pointwise

namespace QPainleve.ChartTransport

section

variable {R A M : Type*} [CommRing R] [Semiring A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {N : Type*} [AddCommGroup N] [Module R N]
    [Module (PowerSeries R) N] [IsScalarTower R (PowerSeries R) N] {ι : N →ₗ[R] M}

variable {F : Aˣ} {X : A} {q : Rˣ}

local notation "C" => Units.map (RingHom.toMonoidHom (algebraMap R A))

/-- At a unit centre the coordinate acts by a formal unit on every lattice, including
a lattice on a disc over a nonreduced base. -/
theorem coordinate_smul_completed {ξ : R} (hξ : IsUnit ξ)
    (hX : ∀ m : N, X • ι m = ι ((PowerSeries.C ξ + PowerSeries.X) • m))
    (L : Submodule (PowerSeries R) N) :
    X • (L.restrictScalars R).map ι = (L.restrictScalars R).map ι := by
  have he : IsUnit (PowerSeries.C ξ + PowerSeries.X) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using hξ)
  rw [Submodule.smul_map_restrictScalars_of_forall ι _ _ hX, Submodule.smul_eq_self_of_isUnit he]

/-- A twist of the complement and a unit change of trivialisation preserve signed
transport of every power-series lattice at a unit centre. -/
theorem zpow_shear_smul_completed {X : Aˣ} (h : F * X = C q * X * F)
    {ξ : R} (hξ : IsUnit ξ) (hX : ∀ m : N, X • ι m = ι ((PowerSeries.C ξ + PowerSeries.X) • m))
    (v : Rˣ) (k i : ℤ) (L : Submodule (PowerSeries R) N) :
    (C v * X ^ k * F) ^ i • (L.restrictScalars R).map ι = F ^ i • (L.restrictScalars R).map ι :=
  zpow_shear_smul h v k i (coordinate_smul_completed (X := X.val) hξ hX L)

end

section

variable {R A M : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {N : Type*} [AddCommMonoid N] [Module R N]
    [Module (PowerSeries R) N] [IsScalarTower R (PowerSeries R) N] {ι : N →ₗ[R] M}

variable {X : A}

/-- At an arbitrary centre, including zero, the equation of the marked section
cuts out the filtration by powers of the formal variable. -/
theorem parameter_smul_completed {ξ : R}
    (hX : ∀ m : N, X • ι m = ι ((PowerSeries.C ξ + PowerSeries.X) • m))
    (L : Submodule (PowerSeries R) N) (n : ℕ) :
    (X - algebraMap R A ξ) ^ n • (L.restrictScalars R).map ι =
      (((PowerSeries.X : PowerSeries R) ^ n • L).restrictScalars R).map ι := by
  refine Submodule.smul_map_restrictScalars_of_forall ι _ _ ?_ _
  intro m
  have he : Function.Semiconj ι ((PowerSeries.X : PowerSeries R) • ·)
      ((X - algebraMap R A ξ) • ·) := by
    intro x
    dsimp only
    rw [sub_smul, hX, add_smul, map_add, algebraMap_smul, ← PowerSeries.algebraMap_eq,
      algebraMap_smul, map_smul ι ξ, add_sub_cancel_left]
  rw [← smul_iterate_apply, ← smul_iterate_apply]
  exact (he.iterate_right n m).symm

end

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {N : Type*} [AddCommGroup N] [Module R N]
    [Module (PowerSeries R) N] [IsScalarTower R (PowerSeries R) N] {ι : N →ₗ[R] M}

variable {F : Aˣ} {X : A} {q : Rˣ}

local notation "C" => Units.map (RingHom.toMonoidHom (algebraMap R A))

/-- Every successive power of the completed filtration lands on the corresponding
power at the translated centre. Both the complementary character and the origin of
the coordinate may be changed. -/
theorem zpow_shear_parameter_completed {X : Aˣ} (h : F * X = C q * X * F)
    (ξ : Rˣ) (i : ℤ)
    (hX : ∀ m : N, X • ι m = ι ((PowerSeries.C ((↑(q ^ i) : R) * ↑ξ) + PowerSeries.X) • m))
    (u v : Rˣ) (k : ℤ) (n : ℕ) (L : Submodule (PowerSeries R) N) :
    (C v * X ^ k * F) ^ i • (((PowerSeries.X : PowerSeries R) ^ n • L).restrictScalars R).map ι =
      (algebraMap R A ↑u * X.val - algebraMap R A ((u : R) * ↑ξ)) ^ n •
        (F ^ i • (L.restrictScalars R).map ι) := by
  have hu : IsUnit (↑(q ^ i) * (ξ : R)) := (q ^ i).isUnit.mul ξ.isUnit
  rw [zpow_shear_smul_completed h hu hX v k i, rescale_sub_coordinate_pow_smul,
    ← parameter_smul_completed (X := X.val) hX,
    zpow_sub_coordinate_pow_smul (X := X.val) (F := F) (q := q)
      (Algebra.mul_eq_smul_of_units_mul_eq h)]

end QPainleve.ChartTransport
