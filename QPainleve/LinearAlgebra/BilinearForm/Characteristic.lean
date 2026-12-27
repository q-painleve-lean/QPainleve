/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Characteristic
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-! # Adjusting a square in an isotropic direction -/

public section

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M}

/-- The characteristic congruence fixes the parity of the square.
Translation along an isotropic degree-one direction then gives a unique
representative of square minus one. -/
theorem IsCharacteristic.existsUnique_add_smul_self_eq_neg_one {δ x : M}
    (hc : B.IsCharacteristic δ) (hs : B.IsSymm) (hδ : B δ δ = 0) (hx : B δ x = 1)
    (h2 : IsLeftRegular (2 : R)) :
    ∃! k : R, B (x + k • δ) (x + k • δ) = -1 := by
  obtain ⟨r, hr⟩ := isCharacteristic_iff.mp hc x
  rw [hx] at hr
  have he (k : R) : B (x + k • δ) (x + k • δ) = B x x + 2 * k := by
    rw [hs.apply_add_self]
    simp [hs.eq x δ, hx, hδ]
  simp only [he]
  have h : B x x + 2 * (r - 1) = -1 := by rw [mul_sub, ← hr]; ring
  exact ⟨r - 1, h, fun y hy ↦ h2 (add_left_cancel (hy.trans h.symm))⟩

end LinearMap.BilinForm
