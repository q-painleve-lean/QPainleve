/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.Perm.Basic

/-! # Simultaneous adjacent swaps on the integer line -/

public section

namespace Equiv.Perm

variable {m : ℤ} (hm : 1 < m) (a : ℤ)

private def exchange (m a x : ℤ) : ℤ :=
  if x ≡ a [ZMOD m] then x + 1 else if x - 1 ≡ a [ZMOD m] then x - 1 else x

include hm in
/-- Adjacent integers cannot start two swaps in the same orbit. -/
theorem periodicSwap_not_consecutive {x : ℤ} (h : x ≡ a [ZMOD m]) :
    ¬ x + 1 ≡ a [ZMOD m] := by
  intro he
  have hd : m ∣ 1 := Int.add_modEq_left_iff.mp (he.trans h.symm)
  exact (not_le.mpr hm) (Int.le_of_dvd zero_lt_one hd)

/-- Exchange every integer congruent to `a` with its immediate successor.
The period bound ensures that all these pairs are disjoint. -/
def periodicSwap (hm : 1 < m) (a : ℤ) : Equiv.Perm ℤ :=
  have invol : Function.Involutive (exchange m a) := by
    intro x
    by_cases h : x ≡ a [ZMOD m]
    · simp [exchange, h, periodicSwap_not_consecutive hm a h]
    by_cases g : x - 1 ≡ a [ZMOD m]
    · simp [exchange, h, g]
    simp [exchange, h, g]
  ⟨exchange m a, exchange m a, invol, invol⟩

theorem periodicSwap_apply (x : ℤ) :
    periodicSwap hm a x =
      if x ≡ a [ZMOD m] then x + 1 else if x - 1 ≡ a [ZMOD m] then x - 1 else x := by rfl

@[simp] theorem periodicSwap_symm : (periodicSwap hm a).symm = periodicSwap hm a := by rfl

@[simp] theorem periodicSwap_left {x : ℤ} (h : x ≡ a [ZMOD m]) :
    periodicSwap hm a x = x + 1 := by rw [periodicSwap_apply, ite_eq_left h]

@[simp] theorem periodicSwap_right {x : ℤ} (h : x ≡ a [ZMOD m]) :
    periodicSwap hm a (x + 1) = x := by
  rw [periodicSwap_apply, ite_eq_right (periodicSwap_not_consecutive hm a h),
    add_sub_cancel_right, ite_eq_left h]

/-- Choice of representative does not affect a simultaneous swap. -/
theorem periodicSwap_congr {b : ℤ} (h : a ≡ b [ZMOD m]) :
    periodicSwap hm a = periodicSwap hm b := by
  ext x
  have he (y : ℤ) : y ≡ a [ZMOD m] ↔ y ≡ b [ZMOD m] :=
    ⟨fun g ↦ g.trans h, fun g ↦ g.trans h.symm⟩
  simp only [periodicSwap_apply, he]

@[simp] theorem periodicSwap_add (x : ℤ) :
    periodicSwap hm a (x + m) = periodicSwap hm a x + m := by
  have he (y : ℤ) : y + m ≡ a [ZMOD m] ↔ y ≡ a [ZMOD m] :=
    ⟨fun h ↦ Int.add_modEq_right.symm.trans h, fun h ↦ Int.add_modEq_right.trans h⟩
  rw [periodicSwap_apply, periodicSwap_apply, add_sub_right_comm]
  simp only [he]
  split_ifs <;> omega

/-- Precisely the adjacent pairs starting in the given residue class
have their order reversed. -/
theorem periodicSwap_inversion_iff {x y : ℤ} (h : x < y) :
    periodicSwap hm a y < periodicSwap hm a x ↔ x ≡ a [ZMOD m] ∧ y = x + 1 := by
  refine ⟨fun h' ↦ ?_, ?_⟩
  · rw [periodicSwap_apply, periodicSwap_apply] at h'
    split_ifs at h' <;> first | exact ⟨by assumption, by omega⟩ | omega
  · rintro ⟨hx, rfl⟩
    rw [periodicSwap_left hm a hx, periodicSwap_right hm a hx]
    omega

end Equiv.Perm
