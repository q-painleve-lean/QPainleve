/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.AddConstMap.Equiv
public import Mathlib.Data.Int.ModEq

/-! # Congruences and translations on the integer line -/

public section

open scoped AddConstMap

/-- A map commuting with one integer translation commutes with every
translation by a multiple of that period. -/
theorem AddConstMapClass.map_add_of_dvd {m d : ℤ} {F : Type*} [FunLike F ℤ ℤ]
    [AddConstMapClass F ℤ ℤ m m] (g : F) (z : ℤ) (hd : m ∣ d) : g (z + d) = g z + d := by
  obtain ⟨k, rfl⟩ := hd
  simpa only [mul_comm m k, zsmul_eq_mul, Int.cast_id] using AddConstMapClass.map_add_zsmul g z k

/-- Equivariance for translation by the period also transports congruences. -/
theorem AddConstEquiv.modEq_apply_iff {m : ℤ} (p : ℤ ≃+c[m, m] ℤ) (x y : ℤ) :
    p x ≡ y [ZMOD m] ↔ x ≡ p.symm y [ZMOD m] := by
  have aux (e : ℤ ≃+c[m, m] ℤ) {a b : ℤ}
      (h : a ≡ b [ZMOD m]) : e a ≡ e b [ZMOD m] := by
    have ht := AddConstMapClass.map_add_of_dvd e a h.dvd
    rw [add_sub_cancel] at ht
    rw [ht]
    exact Int.modEq_iff_dvd.mpr (by rw [add_sub_cancel_left]; exact h.dvd)
  constructor
  · intro h
    simpa using aux p.symm h
  · intro h
    simpa using aux p h
