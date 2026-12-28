/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Pi

/-! # Bounds for integer dot products -/

public section

namespace DotProduct

variable {ι : Type*} [Fintype ι] {d : ι → ℤ} {j : ι}

/-- Lower just one bound of positive weight to put the degree below
any prescribed threshold. -/
theorem exists_lower_bound (hk : 0 < d j) (h : ι → ℤ) (c : ℤ) :
    ∃ b ≤ h, b ⬝ᵥ d < c ∧ ∀ i, i ≠ j → b i = h i := by
  classical
  obtain ⟨n, hn⟩ := exists_lt_nsmul hk (h ⬝ᵥ d - c)
  rw [nsmul_eq_mul] at hn
  refine ⟨h - Pi.single j (n : ℤ), sub_le_self _ (Pi.single_nonneg.mpr (Int.natCast_nonneg _)),
    ?_, fun i hi ↦ by simp [hi]⟩
  rw [sub_dotProduct, single_dotProduct]
  omega

/-- Two distinct positive weights suffice to write any tuple as the
pointwise maximum of two tuples of degree below a given threshold. -/
theorem exists_sup_of_lt (h₂ : ∃ j k, j ≠ k ∧ 0 < d j ∧ 0 < d k) (h : ι → ℤ) (e : ℤ) :
    ∃ a b, a ⬝ᵥ d < e ∧ b ⬝ᵥ d < e ∧ a ⊔ b = h := by
  obtain ⟨j, k, hjk, hj, hk⟩ := h₂
  obtain ⟨a, ha, ha', ea⟩ := exists_lower_bound hj h e
  obtain ⟨b, hb, hb', eb⟩ := exists_lower_bound hk h e
  refine ⟨a, b, ha', hb', le_antisymm (sup_le ha hb) fun i ↦ ?_⟩
  by_cases hi : i = j
  · subst i
    exact (eb j hjk).symm.le.trans le_sup_right
  · exact (ea i hi).symm.le.trans le_sup_left

end DotProduct
