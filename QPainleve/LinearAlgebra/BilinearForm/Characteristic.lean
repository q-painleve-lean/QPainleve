/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Characteristic

/-! # Adjusting a square in an isotropic direction -/

public section

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M] {B : LinearMap.BilinForm ℤ M}

/-- The characteristic congruence fixes the parity of the square.
Translation along an isotropic degree-one direction then gives a unique
representative of square minus one. -/
theorem IsCharacteristic.existsUnique_add_smul_self_eq_neg_one {δ x : M}
    (hc : B.IsCharacteristic δ) (hs : B.IsSymm) (hδ : B δ δ = 0) (hx : B δ x = 1) :
    ∃! k : ℤ, B (x + k • δ) (x + k • δ) = -1 := by
  obtain ⟨r, hr⟩ := isCharacteristic_iff.mp hc x
  rw [hx] at hr
  have he (k : ℤ) : B (x + k • δ) (x + k • δ) = B x x + 2 * k := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs.eq x δ,
      hx, hδ, smul_eq_mul, mul_one, mul_zero]
    omega
  simp only [he]
  exact ⟨r - 1, by omega, fun y hy ↦ by omega⟩

end LinearMap.BilinForm
