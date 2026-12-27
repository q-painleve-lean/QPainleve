/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Logic.Equiv.Defs

/-!
# Monomial fibres of a primitive character

For the primitive exponent vector `(-a, m)`, choosing a Bézout complement
identifies the fibre of `z^(-a) y^m` over `τ` at fixed `z` with roots of
`u^m = τ^n z`. Both coordinates are signed monomials in any commutative group.
-/

public noncomputable section

namespace MonomialFiber

variable {G : Type*} [CommGroup G] {m a ℓ n : ℤ} (h : m * ℓ + a * n = 1)
    (τ z : G)

include h in
/-- The character `y = τ^ℓ u^a` has the prescribed value on the ray. -/
theorem rayEquation {u : G} (hu : u ^ m = τ ^ n * z) :
    z ^ (-a) * (τ ^ ℓ * u ^ a) ^ m = τ := by
  rw [mul_zpow, ← zpow_mul u, mul_comm a, zpow_mul u, hu, mul_zpow, mul_left_comm,
    mul_left_comm (z ^ (-a)), ← mul_assoc, ← zpow_mul, ← zpow_mul, ← zpow_add,
    mul_comm ℓ, mul_comm n, h, zpow_one, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

include h in
/-- The parameter `u = z^ℓ y^n` satisfies the relation of the ramified disc. -/
theorem parameterEquation {y : G} (hy : z ^ (-a) * y ^ m = τ) :
    (z ^ ℓ * y ^ n) ^ m = τ ^ n * z := by
  have he : y ^ m = τ * z ^ a := by
    rw [← hy, mul_right_comm, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  rw [mul_zpow, ← zpow_mul y, mul_comm n, zpow_mul y, he, mul_zpow, mul_left_comm,
    ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm ℓ, h, zpow_one]

/-- Over fixed units `τ,z`, roots of the ramified parameter equation correspond to
points of the toric fibre. Only the Bézout identity is needed. -/
def rayFiberEquiv (h : m * ℓ + a * n = 1) (τ z : G) :
    {u : G // u ^ m = τ ^ n * z} ≃ {y : G // z ^ (-a) * y ^ m = τ} where
  toFun u := ⟨τ ^ ℓ * u.val ^ a, rayEquation h τ z u.property⟩
  invFun y := ⟨z ^ ℓ * y.val ^ n, parameterEquation h τ z y.property⟩
  left_inv u := by
    obtain ⟨u, hu⟩ := u
    apply Subtype.ext
    change z ^ ℓ * (τ ^ ℓ * u ^ a) ^ n = u
    rw [mul_zpow, ← mul_assoc, ← zpow_mul τ, mul_comm ℓ n, zpow_mul τ, mul_comm (z ^ ℓ),
      ← mul_zpow, ← hu, ← zpow_mul, ← zpow_mul, ← zpow_add, h, zpow_one]
  right_inv y := by
    obtain ⟨y, hy⟩ := y
    apply Subtype.ext
    change τ ^ ℓ * (z ^ ℓ * y ^ n) ^ a = y
    rw [← hy, mul_zpow, mul_zpow, mul_mul_mul_comm, ← zpow_mul z, ← zpow_mul z,
      ← zpow_add, Int.neg_mul, mul_comm ℓ a, neg_add_cancel, zpow_zero, one_mul, ← zpow_mul,
      ← zpow_mul, ← zpow_add, mul_comm n, h, zpow_one]

@[simp]
theorem rayFiberEquiv_apply (h : m * ℓ + a * n = 1) (τ z : G)
    (u : {u : G // u ^ m = τ ^ n * z}) :
    (rayFiberEquiv h τ z u).val = τ ^ ℓ * u.val ^ a := by rfl

@[simp]
theorem rayFiberEquiv_symm_apply (h : m * ℓ + a * n = 1) (τ z : G)
    (y : {y : G // z ^ (-a) * y ^ m = τ}) :
    ((rayFiberEquiv h τ z).symm y).val = z ^ ℓ * y.val ^ n := by rfl

/-- Shifting the Bézout coefficients rescales the inverse parameter by `τ^k`. -/
theorem parameter_shift (k : ℤ) {y : G} (hy : z ^ (-a) * y ^ m = τ) :
    z ^ (ℓ - a * k) * y ^ (n + m * k) = τ ^ k * (z ^ ℓ * y ^ n) := by
  rw [← hy, zpow_add, sub_eq_add_neg, zpow_add, mul_zpow, ← zpow_mul, Int.neg_mul,
    ← zpow_mul, mul_mul_mul_comm, mul_comm (z ^ ℓ * y ^ n)]

/-- Changing the parameter and its coefficient together leaves the character
`τ^ℓ u^a` invariant. This applies to every integral Bézout shift. -/
theorem character_shift (a ℓ k : ℤ) (τ u : G) :
    τ ^ (ℓ - a * k) * (τ ^ k * u) ^ a = τ ^ ℓ * u ^ a := by
  rw [mul_zpow, ← mul_assoc, ← zpow_mul, mul_comm k, ← zpow_add, sub_add_cancel]

end MonomialFiber
