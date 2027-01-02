/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Order.Filter.AtTopBot

/-! # Bounds for integer intervals and finite families -/

public section

/-- All members of a finite family of integers lie above a common nonpositive bound. -/
theorem Int.exists_uniform_lower {I : Type*} [Finite I] (c : I → ℤ) :
    ∃ n : ℕ, (fun _ ↦ -(n : ℤ)) ≤ c := by
  obtain ⟨b, hb⟩ := Finite.exists_ge c
  refine ⟨(-b).toNat, fun i ↦ ?_⟩
  have := hb i
  dsimp
  omega

/-- A weighted family of integer bounds eventually lies below a
prescribed tuple as soon as its stationary coordinates do. -/
theorem Int.exists_forall_sub_mul_le {I : Type*} [Finite I]
    {l c : I → ℤ} {b : I → ℕ} (h : ∀ i, b i = 0 → l i ≤ c i) :
    ∃ n : ℕ, ∀ k : ℕ, n ≤ k → (fun i ↦ l i - (k : ℤ) * b i) ≤ c := by
  obtain ⟨n, hn⟩ := Int.exists_uniform_lower (c - l)
  refine ⟨n, fun k hk i ↦ ?_⟩
  by_cases hb : b i = 0
  · simpa [hb] using h i hb
  have hu : -(n : ℤ) ≤ c i - l i := hn i
  have hv := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hb)
  dsimp
  rw [← Nat.cast_mul]
  omega

/-- Repeating a positive integer step as many times as the length of an
interval reaches at least its right endpoint. -/
theorem Int.le_add_toNat_sub_nsmul (n l : ℤ) {b : ℤ} (hb : 0 < b) :
    l ≤ n + (l - n).toNat • b := by
  rw [nsmul_eq_mul]
  have hw := mul_le_mul_of_nonneg_left (show 1 ≤ b from hb) (Int.natCast_nonneg (l - n).toNat)
  omega

open Filter in
/-- An eventually constant integer affine function has zero slope and the given intercept. -/
theorem Int.eq_and_eq_zero_of_eventually_add_mul_eq {a b c : ℤ}
    (h : ∀ᶠ n : ℤ in atTop, a + b * n = c) : a = c ∧ b = 0 := by
  obtain ⟨n, hn, hiff⟩ := ((tendsto_natCast_atTop_atTop.eventually h).and
    (TauCeti.eventually_add_mul_eq_zero_iff (a - c) b)).exists
  rw [← sub_eq_zero (a := a)]
  exact hiff.mp (by rw [sub_add_eq_add_sub, mul_comm, sub_eq_zero]; exact hn)
