/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.CyclicLaplacian
import TauCeti.Data.ZMod.FinEquiv
import Mathlib.Algebra.Order.Group.Unbundled.Int

/-! # Integral energy of a cycle

An integral potential must climb at least once for each unit of height
and descend by the same amount on the complementary arc.
-/

public section

open Matrix

namespace TauCeti

variable {n : ℕ} [NeZero n]

/-- Twice any potential drop is bounded by the energy. The two edges
of a cycle of length two contribute separately. -/
theorem two_mul_sub_le_dotProduct_cyclicLaplacian (x : ZMod n → ℤ) (i j : ZMod n) :
    2 * (x i - x j) ≤ x ⬝ᵥ (cyclicLaplacian n ℤ *ᵥ x) := by
  let d (k : ℕ) := x (i + k) - x (i + k + 1)
  have he (m : ℕ) : ∑ k ∈ Finset.range m, d k = x i - x (i + m) := by
    simpa [d, add_assoc] using Finset.sum_range_sub' (fun k : ℕ ↦ x (i + k)) m
  have ht : ∑ k ∈ Finset.range n, d k = 0 := by simp [he]
  have hs : ∑ k ∈ Finset.range (j - i).val, d k = x i - x j := by simp [he]
  calc
    _ = ∑ k ∈ Finset.range (j - i).val, 2 * d k := by rw [← Finset.mul_sum, hs]
    _ ≤ ∑ k ∈ Finset.range (j - i).val, ((d k)^2 + d k) := by
      exact Finset.sum_le_sum fun k _ ↦ by have := Int.le_self_sq (d k); omega
    _ ≤ ∑ k ∈ Finset.range n, ((d k)^2 + d k) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (ZMod.val_lt (j - i)).le)
      intro k _ _
      have h := Int.le_self_sq (-d k)
      rw [neg_sq] at h
      omega
    _ = _ := by
      rw [Finset.sum_add_distrib, ht, add_zero, dotProduct_cyclicLaplacian_mulVec,
        ← ZMod.sum_val_eq_sum_range (fun k ↦ (d k)^2)]
      exact Fintype.sum_equiv (Equiv.addLeft i) _ _ fun k ↦ by simp [d, sq]

end TauCeti
