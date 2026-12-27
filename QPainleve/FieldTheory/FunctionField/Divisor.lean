/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Basic

/-! # Partial sums of coefficients of a divisor -/

public section

open Finset

namespace TauCeti.Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- At places of degree one the sum of coefficients is bounded by the degree
when every coefficient outside the chosen set is nonnegative. Poles inside
the set are allowed, and the remaining places may have any residue degree. -/
theorem sum_coeff_le_degree (D : Divisor K F) (s : Finset (Place K F))
    (h : ∀ P ∈ s, P.degree = 1) (hout : ∀ P ∉ s, 0 ≤ D.coeff P) :
    ∑ P ∈ s, D.coeff P ≤ Divisor.degree D := by
  classical
  calc
    _ = ∑ P ∈ s, D P * (P.degree : ℤ) := sum_congr rfl fun P hP ↦ by
      rw [h P hP, Nat.cast_one, mul_one]
      rfl
    _ ≤ ∑ P ∈ s ∪ D.support, D P * (P.degree : ℤ) :=
      sum_le_sum_of_subset_of_nonneg subset_union_left fun P _ hP ↦
        mul_nonneg (hout P hP) (Int.natCast_nonneg _)
    _ = Divisor.degree D := by
      rw [Divisor.degree_apply]
      exact (Finsupp.sum_of_support_subset D subset_union_right
        (fun P n ↦ n * (P.degree : ℤ)) (fun _ _ ↦ zero_mul _)).symm

end TauCeti.Divisor
