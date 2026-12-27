/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.IntegralTwist
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Normalization of primitive quantum torus characters
-/

public section

namespace QPainleve.IntegralTorus

variable {a m : ℤ}

/-- The parity correction is one on a primitive character. -/
theorem ε_of_isCoprime (h : IsCoprime a m) : ε (a, m) = 1 := by
  rw [ε_def, ite_eq_right]
  rintro ⟨ha, hm⟩
  have hd := h.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero ha) (Int.dvd_of_emod_eq_zero hm)
  exact (by decide : ¬IsUnit (2 : ℤ)) hd

/-- At the origin the torus normalization cancels the carry in a full turn. -/
theorem weight_neg_fst_of_isCoprime (h : IsCoprime a m) :
    weight (-a, m) = -((a - 1) * (m - 1) / 2) := by
  have he := twice_weight (-a, m)
  rw [ε_of_isCoprime h.neg_left] at he
  dsimp only at he
  ring_nf at he ⊢
  omega

/-- At infinity the opposite character contributes the degree shift m − 1
before taking the normalized inverse. -/
theorem weight_of_isCoprime (h : IsCoprime a m) :
    weight (a, m) = (a - 1) * (m - 1) / 2 + m - 1 := by
  have he := twice_weight (a, m)
  rw [ε_of_isCoprime h] at he
  dsimp only at he
  ring_nf at he ⊢
  omega

end QPainleve.IntegralTorus
