/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Group.MonomialFiber
public import QPainleve.Algebra.Group.Units.PowEq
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
  let ez : {u : Sˣ // u ^ d = τ ^ n * hz.unit} ≃
      {u : Sˣ // u ^ (d : ℤ) = τ ^ n * hz.unit} :=
    Equiv.subtypeEquivRight (fun _ ↦ by rw [zpow_natCast])
  exact (Equiv.subtypeEquivRight (fun u ↦ by rw [he])).trans
    ((Units.powEqEquiv d (τ ^ n * hz.unit)).trans (ez.trans (rayFiberEquiv h τ hz.unit)))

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
  simp only [Equiv.subtypeEquivRight_apply, Units.powEqEquiv_apply, ramifiedFiberEquiv_apply, hu]

/-- The inverse chart sends the signed ray character to the parameter `z^ℓ y^n`. -/
@[simp]
theorem puncturedFiberEquiv_symm_X {d : ℕ} [NeZero d] (h : (d : ℤ) * ℓ + a * n = 1)
    (t : Rˣ) (g : R⟦X⟧ →+* S) (hz : IsUnit (g X))
    (y : {y : Sˣ // hz.unit ^ (-a) * y ^ (d : ℤ) = Units.map (g.comp C : R →* S) t}) :
    ((puncturedFiberEquiv h t g hz).symm y).val X = ↑(hz.unit ^ ℓ * y.val ^ n) := by
  simp only [puncturedFiberEquiv, Equiv.symm_trans_apply, ramifiedFiberEquiv_symm_apply_X]
  simp only [Equiv.subtypeEquivRight_symm_apply, Units.powEqEquiv_symm_apply,
    rayFiberEquiv_symm_apply]

end QPainleve.ToricEndpoint
