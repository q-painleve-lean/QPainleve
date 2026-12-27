/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.Commutator.IntegralPowers
public import TauCeti.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Algebra.Basic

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

section Twists

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {F X : Aˣ} {q : Rˣ}

local notation "C" => Units.map (RingHom.toMonoidHom (algebraMap R A))

private theorem commutes (u : Rˣ) (f : Aˣ) : Commute (C u) f :=
  Commute.units_of_val (Algebra.commutes _ _)

variable (h : F * X = Units.map (algebraMap R A : R →* A) q * X * F)

include h

private theorem commutator_eq : ⁅F, X⁆ = C q := by
  rw [commutatorElement_def, h, mul_inv_cancel_right, mul_inv_cancel_right]
  rfl

/-- Signed iterates multiply the base coordinate by the corresponding power of `q`. -/
theorem zpow_coordinate (i : ℤ) : F ^ i * X = C (q ^ i) * X * F ^ i := by
  have hc : Commute F ⁅F, X⁆ := by rw [commutator_eq h]; exact (commutes q _).symm
  have he := hc.commutatorElement_zpow_left i
  rw [commutator_eq h, ← map_zpow, commutatorElement_def, mul_inv_eq_iff_eq_mul,
    mul_inv_eq_iff_eq_mul] at he
  exact he

/-- Replacing the complementary character by its product with `X^k` contributes
the same triangular factor in positive and negative transport. -/
theorem zpow_shear (k i : ℤ) :
    (X ^ k * F) ^ i = C (q ^ (k * (i * (i - 1) / 2))) * X ^ (k * i) * F ^ i := by
  have hx : Commute X ⁅F, X⁆ := by rw [commutator_eq h]; exact (commutes q _).symm
  have hs : ⁅F, X ^ k⁆ = C (q ^ k) := by
    rw [hx.commutatorElement_zpow_right, commutator_eq h, map_zpow]
  have h₁ : Commute (X ^ k) ⁅F, X ^ k⁆ := hs.symm ▸ (commutes _ _).symm
  have h₂ : Commute F ⁅F, X ^ k⁆ := hs.symm ▸ (commutes _ _).symm
  rw [h₁.mul_zpow_eq_zpow_mul_zpow_mul_commutatorElement_zpow h₂, hs,
    ← map_zpow, ← zpow_mul q, ← zpow_mul X, (commutes _ _).symm.eq, mul_assoc]

/-- A unit renormalisation of the new shift simply raises that unit to the
iteration exponent in addition to the triangular character factor. -/
theorem zpow_twisted_shear (u : Rˣ) (k i : ℤ) :
    (C u * X ^ k * F) ^ i =
      C (u ^ i * q ^ (k * (i * (i - 1) / 2))) * X ^ (k * i) * F ^ i := by
  rw [mul_assoc, (commutes u _).mul_zpow, zpow_shear h, ← map_zpow, ← mul_assoc, ← mul_assoc,
    ← map_mul]

/-- Rescaling the projected character and changing its complement preserve the
commutation relation with the same multiplier. -/
theorem coordinate_change (u v : Rˣ) (k : ℤ) :
    (C v * X ^ k * F) * (C u * X) =
      C q * (C u * X) * (C v * X ^ k * F) := by
  have hw : Commute (C v * X ^ k) (C q * X) :=
    (commutes q _).symm.mul_right ((commutes v X).mul_left ((Commute.refl X).zpow_left k))
  have hs : SemiconjBy (C v * X ^ k * F) X (C q * X) := hw.semiconjBy.mul_left h
  have he := (commutes u _).symm.semiconjBy.mul_right hs
  rw [← mul_assoc (C u), (commutes u (C q)).eq, mul_assoc (C q)] at he
  exact he

section Submodule

variable {M : Type*} [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

omit h in
private theorem scalar_fixes (u : Rˣ) (L : Submodule R M) : C u • L = L := by
  rw [Units.smul_def, Units.coe_map]
  change algebraMap R A (u : R) • L = L
  rw [Submodule.pointwise_smul_def]
  have he : DistribSMul.toLinearMap R M (algebraMap R A ↑u) =
      DistribSMul.toLinearMap R M (u : R) := by
    ext x
    exact algebraMap_smul A _ _
  rw [he, ← Submodule.pointwise_smul_def]
  exact Submodule.smul_eq_self_of_isUnit u.isUnit

/-- Transport by a signed power preserves invariance under the coordinate. -/
theorem coordinate_smul_zpow {L : Submodule R M} (hL : X • L = L) (i : ℤ) :
    X • F ^ i • L = F ^ i • L := by
  have he := congrArg (fun g ↦ g • L) (zpow_coordinate h i)
  rw [mul_smul, hL, mul_smul, mul_smul, scalar_fixes] at he
  exact he.symm

/-- Every lattice over the finite coordinate sees the same transport in either
chart. Only invariance of the starting lattice under the coordinate is required. -/
theorem zpow_shear_smul (u : Rˣ) (k i : ℤ) {L : Submodule R M} (hL : X • L = L) :
    (C u * X ^ k * F) ^ i • L = F ^ i • L := by
  rw [zpow_twisted_shear h, mul_smul, mul_smul, scalar_fixes]
  exact MulAction.mem_stabilizer_iff.mp
    ((MulAction.stabilizer _ (F ^ i • L)).zpow_mem
      (MulAction.mem_stabilizer_iff.mpr (coordinate_smul_zpow h hL i)) _)

end Submodule

end Twists

section Parameters

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {F X : Aˣ} {q : Rˣ}

local notation "C" => Units.map (RingHom.toMonoidHom (algebraMap R A))

/-- Pulling the local equation at `q^i ξ` back to the original chart multiplies it
by the unit `q^i`. This calculation is in the coefficient algebra, before taking
any quotient or completion. -/
theorem zpow_sub_coordinate (h : F * X = C q * X * F) (ξ : R) (i : ℤ) :
    (↑(F ^ i) : A) * (X.val - algebraMap R A (↑(q ^ i) * ξ)) =
      (↑(q ^ i) : R) • (X.val - algebraMap R A ξ) * ↑(F ^ i) := by
  have he := congrArg Units.val (zpow_coordinate h i)
  simp only [Units.val_mul, Units.coe_map] at he
  rw [mul_sub, he, ← Algebra.commutes, map_mul,
    Algebra.smul_def, mul_sub, sub_mul]
  rfl

/-- Simultaneous rescaling of the coordinate and its centre changes the local
equation by the same coefficient unit. -/
theorem rescale_sub_coordinate (X : Aˣ) (ξ : R) (u : Rˣ) :
    ↑(C u * X) - algebraMap R A (↑u * ξ) = (u : R) • (X.val - algebraMap R A ξ) := by
  rw [Units.val_mul, Units.coe_map, map_mul, Algebra.smul_def, mul_sub]
  rfl

variable {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Multiplication of a local equation by a scalar unit preserves the image
of every integral nonnegative power on a lattice. -/
theorem rescale_sub_coordinate_pow_smul (X : Aˣ) (ξ : R) (u : Rˣ) (n : ℕ)
    (L : Submodule R M) :
    (↑(C u * X) - algebraMap R A (↑u * ξ)) ^ n • L =
      (X.val - algebraMap R A ξ) ^ n • L := by
  rw [rescale_sub_coordinate, smul_pow, Algebra.smul_def, mul_smul]
  exact scalar_fixes (u ^ n) _

/-- Transport respects each power of the local parameter on every submodule.
Consequently any pair of prescribed powers bounding a lattice transports to the
same pair of powers at the new centre. -/
theorem zpow_sub_coordinate_pow_smul (h : F * X = C q * X * F)
    (ξ : R) (i : ℤ) (n : ℕ) (L : Submodule R M) :
    F ^ i • ((X.val - algebraMap R A (↑(q ^ i) * ξ)) ^ n • L) =
      (X.val - algebraMap R A ξ) ^ n • F ^ i • L := by
  have hc : SemiconjBy (↑(F ^ i) : A) (X.val - algebraMap R A (↑(q ^ i) * ξ))
      ((↑(q ^ i) : R) • (X.val - algebraMap R A ξ)) := zpow_sub_coordinate h ξ i
  rw [Units.smul_def, ← mul_smul, (hc.pow_right n).eq, smul_pow, Algebra.smul_def,
    mul_smul, mul_smul]
  exact scalar_fixes ((q ^ i) ^ n) _

/-- The same identity acts on arbitrary powers of a rescaled parameter. In particular,
a changed chart gives exactly the same transported upper and lower bounds for the
lattice at every signed step. -/
theorem zpow_chart_parameter_smul (h : F * X = C q * X * F)
    (u v : Rˣ) (ξ : R) (k i : ℤ) (n : ℕ) {L : Submodule R M} (hL : X • L = L) :
    (C v * X ^ k * F) ^ i •
        ((↑(C u * X) - algebraMap R A (↑u * (↑(q ^ i) * ξ))) ^ n • L) =
      (X.val - algebraMap R A ξ) ^ n • F ^ i • L := by
  have hc : X.val * (X.val - algebraMap R A (↑(q ^ i) * ξ)) =
      (X.val - algebraMap R A (↑(q ^ i) * ξ)) * X.val := by
    rw [mul_sub, sub_mul, Algebra.commutes]
  have hi : X • ((X.val - algebraMap R A (↑(q ^ i) * ξ)) ^ n • L) =
      (X.val - algebraMap R A (↑(q ^ i) * ξ)) ^ n • L := by
    rw [Units.smul_def, ← mul_smul, (Commute.pow_right hc n).eq, mul_smul]
    exact congrArg (_ • ·) hL
  rw [rescale_sub_coordinate_pow_smul, zpow_shear_smul h v k i hi,
    zpow_sub_coordinate_pow_smul h]

end Parameters

end QPainleve.ChartTransport
