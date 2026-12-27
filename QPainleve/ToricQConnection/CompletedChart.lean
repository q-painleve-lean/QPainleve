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
over `R⟦Z⟧`. Every lattice is stable under multiplication by this coordinate. The
new chart therefore transports it to exactly the same submodule, and the same holds
for its full filtration by powers of `Z`. No boundedness of the step or of the
coefficient ring is required.
-/

public section

open scoped Pointwise

namespace QPainleve.ChartTransport

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module (PowerSeries R) M] [IsScalarTower R (PowerSeries R) M]

open PowerSeries in
private theorem restrict_eq_of_smul (x : A) (z : PowerSeries R)
    (hx : ∀ m : M, x • m = z • m) (L : Submodule (PowerSeries R) M) :
    x • L.restrictScalars R = (z • L).restrictScalars R := by
  apply SetLike.coe_injective
  rw [Submodule.coe_pointwise_smul, Submodule.coe_restrictScalars,
    Submodule.coe_restrictScalars, Submodule.coe_pointwise_smul]
  ext m
  simp only [Set.mem_smul_set, hx]

variable {F X : Aˣ} {q : Rˣ}

local notation "C" => Units.map (RingHom.toMonoidHom (algebraMap R A))

/-- At a unit centre the coordinate acts by a formal unit on every lattice, including
a lattice on a disc over a nonreduced base. -/
theorem coordinate_smul_completed {ξ : R} (hξ : IsUnit ξ)
    (hX : ∀ m : M, X • m = (PowerSeries.C ξ + PowerSeries.X) • m)
    (L : Submodule (PowerSeries R) M) :
    X • L.restrictScalars R = L.restrictScalars R := by
  have he : IsUnit (PowerSeries.C ξ + PowerSeries.X) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using hξ)
  rw [Units.smul_def, restrict_eq_of_smul _ _ hX, Submodule.smul_eq_self_of_isUnit he]

/-- At an arbitrary centre, including zero, the equation of the marked section
cuts out the filtration by powers of the formal variable. -/
theorem parameter_smul_completed {ξ : R}
    (hX : ∀ m : M, X • m = (PowerSeries.C ξ + PowerSeries.X) • m)
    (L : Submodule (PowerSeries R) M) (n : ℕ) :
    (X.val - algebraMap R A ξ) ^ n • L.restrictScalars R =
      ((PowerSeries.X : PowerSeries R) ^ n • L).restrictScalars R := by
  refine restrict_eq_of_smul _ _ ?_ _
  intro m
  have he (m : M) : (X.val - algebraMap R A ξ) • m = (PowerSeries.X : PowerSeries R) • m := by
    rw [sub_smul, ← Units.smul_def, hX, add_smul, algebraMap_smul, ← PowerSeries.algebraMap_eq,
      algebraMap_smul, add_sub_cancel_left]
  induction n generalizing m with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, he, ih, pow_succ', mul_smul]

/-- A twist of the complement and a unit change of trivialisation preserve signed
transport of every power-series lattice at a unit centre. -/
theorem zpow_shear_smul_completed (h : F * X = C q * X * F)
    {ξ : R} (hξ : IsUnit ξ) (hX : ∀ m : M, X • m = (PowerSeries.C ξ + PowerSeries.X) • m)
    (v : Rˣ) (k i : ℤ) (L : Submodule (PowerSeries R) M) :
    (C v * X ^ k * F) ^ i • L.restrictScalars R = F ^ i • L.restrictScalars R :=
  zpow_shear_smul h v k i (coordinate_smul_completed hξ hX L)

/-- Every successive power of the completed filtration lands on the corresponding
power at the translated centre. Both the complementary character and the origin of
the coordinate may be changed. -/
theorem zpow_shear_parameter_completed (h : F * X = C q * X * F)
    (ξ : Rˣ) (i : ℤ)
    (hX : ∀ m : M, X • m = (PowerSeries.C ((↑(q ^ i) : R) * ↑ξ) + PowerSeries.X) • m)
    (u v : Rˣ) (k : ℤ) (n : ℕ) (L : Submodule (PowerSeries R) M) :
    (C v * X ^ k * F) ^ i • ((PowerSeries.X : PowerSeries R) ^ n • L).restrictScalars R =
      (↑(C u * X) - algebraMap R A ((u : R) * ↑ξ)) ^ n • (F ^ i • L.restrictScalars R) := by
  have hu : IsUnit (↑(q ^ i) * (ξ : R)) := (q ^ i).isUnit.mul ξ.isUnit
  rw [zpow_shear_smul_completed h hu hX v k i, rescale_sub_coordinate_pow_smul,
    ← parameter_smul_completed hX, zpow_sub_coordinate_pow_smul h]

end QPainleve.ChartTransport
