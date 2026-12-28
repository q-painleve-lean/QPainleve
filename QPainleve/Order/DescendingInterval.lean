/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int

/-! # Integer intervals and descending flags -/

public section

namespace QPainleve

/-- Apply a result on finite descending flags to an integer interval. -/
theorem interval_of_descending_flag {α : Type*} [Preorder α] {T : α → α → Prop}
    (flag : ∀ (L : ℕ → α) (d : ℕ), (∀ i < d, L (i + 1) ≤ L i) →
      (∀ i < d, T (L i) (L (i + 1))) → L d ≤ L 0 ∧ T (L 0) (L d))
    {F : ℤ → α} {l r : ℤ}
    (ha : ∀ j, l ≤ j → j < r → F (j + 1) ≤ F j) (h : l ≤ r)
    (hp : ∀ j, l ≤ j → j < r → T (F j) (F (j + 1))) : T (F l) (F r) := by
  have he : l + ↑(r - l).toNat = r := by omega
  have e := flag (fun n ↦ F (l + n)) (r - l).toNat
    (fun i _ ↦ by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact ha _ (by omega) (by omega)) (fun i hi ↦ by
      have h := hp (l + i) (by omega) (by omega)
      rw [show l + (i : ℤ) + 1 = l + ↑(i + 1) by omega] at h
      exact h)
  simpa only [show l + ↑(0 : ℕ) = l by omega, he] using e.2

end QPainleve
