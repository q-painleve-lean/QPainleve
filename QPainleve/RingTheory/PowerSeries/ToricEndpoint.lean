/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Group.MonomialFiber
public import QPainleve.RingTheory.PowerSeries.Ramified

/-!
# Ramified parameters at toric endpoints

A Bézout identity for the signed ray coordinates identifies the fibre
`z^(-a) y^m = τ` on a punctured disc with the fibre of the ramified power-series
chart `u^m = τ^n z`. The construction works in the units of any test ring.
-/

public noncomputable section

namespace QPainleve.ToricEndpoint

open PowerSeries MonomialFiber

variable {a ℓ n : ℤ}
variable {R S : Type*} [CommRing R] [CommRing S]

private def unitRootEquiv {T : Type*} [Monoid T] (d : ℕ) [NeZero d] (v : Tˣ) :
    {u : T // u ^ d = ↑v} ≃ {u : Tˣ // u ^ (d : ℤ) = v} where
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
  exact congrArg Units.val (rayFiberEquiv_symm_apply h _ hz.unit y)

end QPainleve.ToricEndpoint
