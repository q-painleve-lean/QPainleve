/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.ZMod.Basic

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
/-- The parameter `u = z^ℓ y^n` satisfies the relation of the ramified disc. -/
theorem parameterEquation {y : G} (hy : z ^ (-a) * y ^ m = τ) :
    (z ^ ℓ * y ^ n) ^ m = τ ^ n * z := by
  rw [zpow_neg, inv_mul_eq_iff_eq_mul] at hy
  rw [mul_zpow, zpow_comm y n m, hy, mul_zpow, ← mul_assoc, ← zpow_mul' z,
    ← zpow_mul z, ← zpow_add, h, zpow_one, mul_comm]

include h in
/-- The character `y = τ^ℓ u^a` has the prescribed value on the ray. -/
theorem rayEquation {u : G} (hu : u ^ m = τ ^ n * z) :
    z ^ (-a) * (τ ^ ℓ * u ^ a) ^ m = τ := by
  rw [zpow_neg, inv_mul_eq_iff_eq_mul]
  have hs : m * ℓ + n * a = 1 := by rw [mul_comm n, h]
  apply parameterEquation hs z τ
  rwa [zpow_neg, inv_mul_eq_iff_eq_mul]

include h in
private theorem recoverParameter {u : G} (hu : u ^ m = τ ^ n * z) :
    z ^ ℓ * (τ ^ ℓ * u ^ a) ^ n = u := by
  rw [mul_zpow, ← mul_assoc, zpow_comm τ ℓ n, mul_comm (z ^ ℓ), ← mul_zpow, ← hu,
    ← zpow_mul, ← zpow_mul, ← zpow_add, h, zpow_one]

/-- Over fixed units `τ,z`, roots of the ramified parameter equation correspond to
points of the toric fibre. Only the Bézout identity is needed. -/
def rayFiberEquiv (h : m * ℓ + a * n = 1) (τ z : G) :
    {u : G // u ^ m = τ ^ n * z} ≃ {y : G // z ^ (-a) * y ^ m = τ} where
  toFun u := ⟨τ ^ ℓ * u.val ^ a, rayEquation h τ z u.property⟩
  invFun y := ⟨z ^ ℓ * y.val ^ n, parameterEquation h τ z y.property⟩
  left_inv u := Subtype.ext (recoverParameter h τ z u.property)
  right_inv y := by
    have hs : m * ℓ + n * a = 1 := by rw [mul_comm n, h]
    obtain ⟨y, hy⟩ := y
    rw [zpow_neg, inv_mul_eq_iff_eq_mul] at hy
    exact Subtype.ext (recoverParameter hs z τ hy)

@[simp]
theorem rayFiberEquiv_apply (h : m * ℓ + a * n = 1) (τ z : G)
    (u : {u : G // u ^ m = τ ^ n * z}) :
    (rayFiberEquiv h τ z u).val = τ ^ ℓ * u.val ^ a := by rfl

@[simp]
theorem rayFiberEquiv_symm_apply (h : m * ℓ + a * n = 1) (τ z : G)
    (y : {y : G // z ^ (-a) * y ^ m = τ}) :
    ((rayFiberEquiv h τ z).symm y).val = z ^ ℓ * y.val ^ n := by rfl

/-- Shearing the second coordinate preserves the Bézout relation. -/
theorem shear_bezout (h : m * ℓ + a * n = 1) (k : ℤ) :
    m * (ℓ - k * n) + (a + k * m) * n = 1 := by
  rw [mul_sub, add_mul, mul_comm k m, mul_assoc m k n, add_comm (a * n), ← add_assoc,
    sub_add_cancel, h]

/-- Shifting the Bézout coefficients rescales the inverse parameter by `τ^k`. -/
theorem parameter_shift (k : ℤ) {y : G} (hy : z ^ (-a) * y ^ m = τ) :
    z ^ (ℓ - a * k) * y ^ (n + m * k) = τ ^ k * (z ^ ℓ * y ^ n) := by
  rw [← hy, zpow_add, sub_eq_add_neg, zpow_add, mul_zpow, ← zpow_mul, Int.neg_mul,
    ← zpow_mul, mul_mul_mul_comm, mul_comm (z ^ ℓ * y ^ n)]

/-- Changing the parameter and its coefficient together leaves the character
`τ^ℓ u^a` invariant. This applies to every integral Bézout shift. -/
theorem character_shift (a ℓ k : ℤ) (τ u : G) :
    τ ^ (ℓ - a * k) * (τ ^ k * u) ^ a = τ ^ ℓ * u ^ a := by
  rw [mul_zpow, ← mul_assoc, ← zpow_mul', ← zpow_add, sub_add_cancel]

/-- Reassemble a signed power from its residue and the contribution from whole turns. -/
theorem residue_mul_turns_eq_zpow {m : ℕ} [NeZero m] (α γ : G) {δ : G}
    (hc : γ ^ (m : ℤ) = α * δ ^ n) (s : ℤ) :
    γ ^ (s : ZMod m).val * α ^ (s / m) * δ ^ (n * (s / m)) = γ ^ s := by
  rw [mul_assoc, zpow_mul, ← mul_zpow, ← hc, ← zpow_mul, ← zpow_natCast,
    ZMod.val_intCast, ← zpow_add, Int.emod_add_mul_ediv]

end MonomialFiber
