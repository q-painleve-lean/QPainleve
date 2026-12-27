/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Data.ZMod.Units
public import Mathlib.Data.Rat.Lemmas

/-! # Unit residues and reduced fractions -/

public section

/-- A Bézout identity with the modulus gives a unit residue. -/
theorem ZMod.isUnit_intCast_of_bezout {m : ℕ} {a ℓ r : ℤ}
    (h : (m : ℤ) * ℓ + a * r = 1) : IsUnit (a : ZMod m) :=
  (ZMod.isUnit_intCast_iff_isCoprime a m).mpr ⟨ℓ, r, by rwa [mul_comm ℓ, mul_comm r]⟩

/-- Two fractions with positive denominators and invertible residue
numerators agree only when both numerators and denominators agree. -/
theorem ZMod.eq_of_div_eq_of_isUnit {m n : ℕ} [NeZero m] [NeZero n] {a b : ℤ}
    (ha : IsUnit (a : ZMod m))
    (hb : IsUnit (b : ZMod n)) (h : (a : ℚ) / m = (b : ℚ) / n) :
    a = b ∧ m = n := by
  have he := Rat.div_int_inj (a := a) (c := b) (b := m) (d := n)
    (by exact_mod_cast NeZero.pos m) (by exact_mod_cast NeZero.pos n)
    (Int.isUnit_intCast_iff_gcd_eq_one.mp ha) (Int.isUnit_intCast_iff_gcd_eq_one.mp hb)
    (by push_cast; exact h)
  exact ⟨he.1, Int.ofNat_inj.mp he.2⟩
