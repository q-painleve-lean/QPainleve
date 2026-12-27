/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.Commutator.IntegralPowers
public import QPainleve.Algebra.Module.Submodule.Pointwise
public import QPainleve.Algebra.Algebra.Units
import Mathlib.GroupTheory.OrderOfElement

/-!
# Coordinate changes for transport of finite-site lattices

The relation `F X = q X F` holds on the ambient rational module. Replace a complementary
character by its product with an integral power of the projected coordinate. The new
transport is a unit multiple of `X^k F`. The two transports give identical lattices for
all signed powers, since the triangular multiplier and the coordinate are units at a
finite nonzero site. We also track powers of the local equation under transport and
changes of the coordinate origin.
-/

public section

open scoped commutatorElement Pointwise

namespace QPainleve.ChartTransport

section Coordinate

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {F : Aˣ} {X : A} {q : Rˣ}
    (h : (F : A) * X = algebraMap R A (↑q) * X * (F : A))

include h

/-- Signed iterates multiply an arbitrary base coordinate by the corresponding
power of `q`. This includes the formal parameter at the origin. -/
theorem zpow_coordinate (i : ℤ) :
    (↑(F ^ i) : A) * X = algebraMap R A (↑(q ^ i)) * X * (↑(F ^ i) : A) := by
  let T (k : ℤ) := algebraMap R A (↑(q ^ k)) * X
  have step (k : ℤ) : SemiconjBy (F : A) (T k) (T (k + 1)) := by
    unfold SemiconjBy T
    rw [← mul_assoc, ← Algebra.commutes, mul_assoc, h, zpow_add, zpow_one,
      Units.val_mul, map_mul, ← mul_assoc, ← mul_assoc]
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add, zpow_one, ((Commute.refl F).zpow_left _).eq, Units.val_mul]
    exact (step _).mul_left ih
  | pred i ih =>
    rw [zpow_sub_one, ((Commute.refl F).zpow_left _).inv_right.eq, Units.val_mul]
    have hi := (step (-(i : ℤ) - 1)).units_inv_symm_left
    rw [sub_add_cancel] at hi
    exact hi.mul_left ih

/-- Transport by a signed power preserves invariance under the coordinate. -/
theorem coordinate_smul_zpow {M : Type*} [AddCommMonoid M] [Module R M] [Module A M]
    [IsScalarTower R A M] {L : Submodule R M} (hL : X • L = L) (i : ℤ) :
    X • F ^ i • L = F ^ i • L := by
  have he := congrArg (fun g ↦ g • L) (zpow_coordinate h i)
  rw [mul_smul, hL, mul_smul, mul_smul] at he
  exact (Submodule.units_map_algebraMap_smul (A := A) (q ^ i) _).symm.trans he.symm

end Coordinate

section Twists

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {F X : Aˣ} {q : Rˣ}

local notation "C" => Units.map (algebraMap R A : R →* A)

variable (h : F * X = Units.map (algebraMap R A : R →* A) q * X * F)

include h

/-- Replacing the complementary character by its product with `X^k` contributes
the same triangular factor in positive and negative transport. -/
theorem zpow_shear (k i : ℤ) :
    (X ^ k * F) ^ i = C (q ^ (k * (i * (i - 1) / 2))) * X ^ (k * i) * F ^ i := by
  have he : ⁅F, X⁆ = C q := commutatorElement_eq_iff_mul_eq.mpr h
  have hx : Commute X ⁅F, X⁆ := by rw [he]; exact (Algebra.commute_units_map_left q _).symm
  have hs : ⁅F, X ^ k⁆ = C (q ^ k) := by
    rw [hx.commutatorElement_zpow_right, he, map_zpow]
  have h₁ : Commute (X ^ k) ⁅F, X ^ k⁆ := hs.symm ▸ (Algebra.commute_units_map_left _ _).symm
  have h₂ : Commute F ⁅F, X ^ k⁆ := hs.symm ▸ (Algebra.commute_units_map_left _ _).symm
  rw [h₁.mul_zpow_eq_zpow_mul_zpow_mul_commutatorElement_zpow h₂, hs,
    ← map_zpow, ← zpow_mul q, ← zpow_mul X, (Algebra.commute_units_map_left _ _).symm.eq, mul_assoc]

/-- A unit renormalisation of the new shift simply raises that unit to the
iteration exponent in addition to the triangular character factor. -/
theorem zpow_twisted_shear (u : Rˣ) (k i : ℤ) :
    (C u * X ^ k * F) ^ i =
      C (u ^ i * q ^ (k * (i * (i - 1) / 2))) * X ^ (k * i) * F ^ i := by
  rw [mul_assoc, (Algebra.commute_units_map_left u _).mul_zpow, zpow_shear h, ← map_zpow,
    ← mul_assoc, ← mul_assoc,
    ← map_mul]

/-- Rescaling the projected character and changing its complement preserve the
commutation relation with the same multiplier. -/
theorem coordinate_change (u v : Rˣ) (k : ℤ) :
    (C v * X ^ k * F) * (C u * X) =
      C q * (C u * X) * (C v * X ^ k * F) := by
  have hw : Commute (C v * X ^ k) (C q * X) :=
    (Algebra.commute_units_map_left q _).symm.mul_right
      ((Algebra.commute_units_map_left v X).mul_left ((Commute.refl X).zpow_left k))
  have hs : SemiconjBy (C v * X ^ k * F) X (C q * X) := hw.semiconjBy.mul_left h
  have he := (Algebra.commute_units_map_left u _).symm.semiconjBy.mul_right hs
  rw [← mul_assoc (C u), (Algebra.commute_units_map_left u (C q)).eq, mul_assoc (C q)] at he
  exact he

section Submodule

variable {M : Type*} [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Every lattice over the finite coordinate sees the same transport in either
chart. Only invariance of the starting lattice under the coordinate is required. -/
theorem zpow_shear_smul (u : Rˣ) (k i : ℤ) {L : Submodule R M} (hL : X • L = L) :
    (C u * X ^ k * F) ^ i • L = F ^ i • L := by
  rw [zpow_twisted_shear h, mul_smul, mul_smul, Submodule.units_map_algebraMap_smul]
  exact smul_eq_self_of_mem_zpowers (Subgroup.zpow_mem_zpowers X (k * i))
    (coordinate_smul_zpow (X := X.val) (congrArg Units.val h) hL i)

end Submodule

end Twists

section Parameters

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {F : Aˣ} {X : A} {q : Rˣ}

local notation "C" => Units.map (algebraMap R A : R →* A)

/-- Pulling the local equation at `q^i ξ` back to the original chart multiplies it
by the unit `q^i`. This calculation is in the coefficient algebra, before taking
any quotient or completion. -/
theorem zpow_sub_coordinate (h : (F : A) * X = algebraMap R A (↑q) * X * (F : A)) (ξ : R) (i : ℤ) :
    (↑(F ^ i) : A) * (X - algebraMap R A (↑(q ^ i) * ξ)) =
      (↑(q ^ i) : R) • (X - algebraMap R A ξ) * ↑(F ^ i) := by
  rw [mul_sub, zpow_coordinate h, ← Algebra.commutes, map_mul,
    Algebra.smul_def, mul_sub, sub_mul]

/-- Simultaneous rescaling of the coordinate and its centre changes the local
equation by the same coefficient unit. -/
theorem rescale_sub_coordinate (X : A) (ξ : R) (u : Rˣ) :
    algebraMap R A ↑u * X - algebraMap R A (↑u * ξ) = (u : R) • (X - algebraMap R A ξ) := by
  rw [map_mul, Algebra.smul_def, mul_sub]

variable {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Multiplication of a local equation by a scalar unit preserves the image
of every integral nonnegative power on a lattice. -/
theorem rescale_sub_coordinate_pow_smul (X : A) (ξ : R) (u : Rˣ) (n : ℕ)
    (L : Submodule R M) :
    (algebraMap R A ↑u * X - algebraMap R A (↑u * ξ)) ^ n • L =
      (X - algebraMap R A ξ) ^ n • L := by
  rw [rescale_sub_coordinate, smul_pow, Algebra.smul_def, mul_smul]
  exact Submodule.units_map_algebraMap_smul (A := A) (u ^ n) _

/-- Transport respects each power of the local parameter on every submodule.
Consequently any pair of prescribed powers bounding a lattice transports to the
same pair of powers at the new centre. -/
theorem zpow_sub_coordinate_pow_smul (h : (F : A) * X = algebraMap R A (↑q) * X * (F : A))
    (ξ : R) (i : ℤ) (n : ℕ) (L : Submodule R M) :
    F ^ i • ((X - algebraMap R A (↑(q ^ i) * ξ)) ^ n • L) =
      (X - algebraMap R A ξ) ^ n • F ^ i • L := by
  have hc : SemiconjBy (↑(F ^ i) : A) (X - algebraMap R A (↑(q ^ i) * ξ))
      ((↑(q ^ i) : R) • (X - algebraMap R A ξ)) := zpow_sub_coordinate h ξ i
  rw [Units.smul_def, ← mul_smul, (hc.pow_right n).eq, smul_pow, Algebra.smul_def,
    mul_smul, mul_smul]
  exact Submodule.units_map_algebraMap_smul (A := A) ((q ^ i) ^ n) _

/-- The same identity acts on arbitrary powers of a rescaled parameter. In particular,
a changed chart gives exactly the same transported upper and lower bounds for the
lattice at every signed step. -/
theorem zpow_chart_parameter_smul {X : Aˣ} (h : F * X = C q * X * F)
    (u v : Rˣ) (ξ : R) (k i : ℤ) (n : ℕ) {L : Submodule R M} (hL : X • L = L) :
    (C v * X ^ k * F) ^ i •
        ((algebraMap R A ↑u * X.val - algebraMap R A (↑u * (↑(q ^ i) * ξ))) ^ n • L) =
      (X.val - algebraMap R A ξ) ^ n • F ^ i • L := by
  have hi : X • ((X.val - algebraMap R A (↑(q ^ i) * ξ)) ^ n • L) =
      (X.val - algebraMap R A (↑(q ^ i) * ξ)) ^ n • L := by
    rw [Units.smul_def, ← mul_smul,
      Algebra.mul_sub_algebraMap_pow_commutes X.val (↑(q ^ i) * ξ) n, mul_smul]
    exact congrArg (_ • ·) hL
  rw [rescale_sub_coordinate_pow_smul, zpow_shear_smul h v k i hi,
    zpow_sub_coordinate_pow_smul (X := X.val) (congrArg Units.val h)]

end Parameters

end QPainleve.ChartTransport
