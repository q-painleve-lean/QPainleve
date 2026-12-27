/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.RingTheory.PowerSeries.Ramified

/-!
# Ramified parameters at toric endpoints

A Bézout identity for the signed ray coordinates identifies the fibre
`z^(-a) y^m = τ` on a punctured disc with the fibre of the ramified power-series
chart `u^m = τ^n z`. The construction works in the units of any test ring.
-/

public noncomputable section

namespace QPainleve.ToricEndpoint

open PowerSeries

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
      ← zpow_add, neg_mul, mul_comm ℓ a, neg_add_cancel, zpow_zero, one_mul, ← zpow_mul,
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
  rw [← hy, zpow_add, sub_eq_add_neg, zpow_add, mul_zpow, ← zpow_mul, neg_mul,
    ← zpow_mul, mul_mul_mul_comm, mul_comm (z ^ ℓ * y ^ n)]

/-- Changing the parameter and its coefficient together leaves the character
`τ^ℓ u^a` invariant. This applies to every integral Bézout shift. -/
theorem character_shift (a ℓ k : ℤ) (τ u : G) :
    τ ^ (ℓ - a * k) * (τ ^ k * u) ^ a = τ ^ ℓ * u ^ a := by
  rw [mul_zpow, ← mul_assoc, ← zpow_mul, mul_comm k, ← zpow_add, sub_add_cancel]

variable {R S : Type*} [CommRing R] [CommRing S]

private def unitRootEquiv (d : ℕ) [NeZero d] (v : Sˣ) :
    {u : S // u ^ d = ↑v} ≃ {u : Sˣ // u ^ (d : ℤ) = v} where
  toFun u :=
    let hu := (isUnit_pow_iff (a := u.val) (NeZero.ne d)).mp (u.property.symm ▸ v.isUnit)
    ⟨hu.unit, by
      apply Units.ext
      rw [zpow_natCast, Units.val_pow_eq_pow_val, hu.unit_spec, u.property]⟩
  invFun u := ⟨u.val, by rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, u.property]⟩
  left_inv u := by apply Subtype.ext; rfl
  right_inv y := by apply Subtype.ext; apply Units.ext; rfl

/-- On the punctured disc the root parameter and the character describe the same
fibre. No invertibility of the integer degree in the coefficient ring is required. -/
def puncturedFiberEquiv {d : ℕ} [NeZero d] (h : (d : ℤ) * ℓ + a * n = 1)
    (t : Rˣ) (g : R⟦X⟧ →+* S) (hz : IsUnit (g X)) :
    {F : R⟦X⟧ →+* S // ∀ f, F (ramifiedExpansion d (t ^ n) f) = g f} ≃
      {y : Sˣ // hz.unit ^ (-a) * y ^ (d : ℤ) = Units.map (g.comp C : R →* S) t} := by
  let τ := Units.map (g.comp C : R →* S) t
  have he : g (C (↑(t ^ n) : R) * X) = ↑(τ ^ n * hz.unit) := by
    simp [τ, ← map_zpow]
  refine (ramifiedFiberEquiv d (t ^ n) g).trans ?_
  exact (Equiv.subtypeEquivRight (fun u ↦ by rw [he])).trans
    ((unitRootEquiv d (τ ^ n * hz.unit)).trans (rayFiberEquiv h τ hz.unit))

/-- The toric character at a lifted point is `τ^ℓ u^a` with `u` the image of the
ramified parameter. This covers negative as well as positive values of `a`. -/
theorem puncturedFiberEquiv_apply {d : ℕ} [NeZero d] (h : (d : ℤ) * ℓ + a * n = 1)
    (t : Rˣ) (g : R⟦X⟧ →+* S) (hz : IsUnit (g X))
    (F : {F : R⟦X⟧ →+* S // ∀ f, F (ramifiedExpansion d (t ^ n) f) = g f})
    (u : Sˣ) (hu : ↑u = F.val X) :
    (puncturedFiberEquiv h t g hz F).val = (Units.map (g.comp C : R →* S) t) ^ ℓ * u ^ a := by
  simp only [puncturedFiberEquiv, Equiv.trans_apply, rayFiberEquiv_apply]
  congr 2
  apply Units.ext
  exact (ramifiedFiberEquiv_apply d (t ^ n) g F).trans hu.symm

/-- The inverse chart sends the signed ray character to the parameter `z^ℓ y^n`. -/
theorem puncturedFiberEquiv_symm_X {d : ℕ} [NeZero d] (h : (d : ℤ) * ℓ + a * n = 1)
    (t : Rˣ) (g : R⟦X⟧ →+* S) (hz : IsUnit (g X))
    (y : {y : Sˣ // hz.unit ^ (-a) * y ^ (d : ℤ) = Units.map (g.comp C : R →* S) t}) :
    ((puncturedFiberEquiv h t g hz).symm y).val X = ↑(hz.unit ^ ℓ * y.val ^ n) := by
  rw [← ramifiedFiberEquiv_apply d (t ^ n) g]
  simp only [puncturedFiberEquiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  rfl

end QPainleve.ToricEndpoint
