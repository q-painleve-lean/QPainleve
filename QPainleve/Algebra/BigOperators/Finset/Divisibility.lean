/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Testing divisibility by a product one factor at a time -/

public section

namespace Finset

variable {ι M : Type*} [DecidableEq ι] [CommMonoid M] (s : Finset ι) {f : ι → M} {x : M}

/-- To prove that a product divides `x`, test each factor on those `y`
for which multiplying by the complementary product gives a multiple of
`x`. Factors may repeat and cancellation in the monoid is unnecessary. -/
theorem prod_dvd_of_dvd_prod_erase_mul
    (h : ∀ i ∈ s, ∀ y, x ∣ (∏ j ∈ s.erase i, f j) * y → f i ∣ y) :
    (∏ i ∈ s, f i) ∣ x := by
  induction s using Finset.induction_on generalizing x with
  | empty => rw [prod_empty]; exact one_dvd _
  | @insert a s ha ih =>
    obtain ⟨y, rfl⟩ := h a (mem_insert_self ..) x (dvd_mul_left ..)
    rw [prod_insert ha]
    refine mul_dvd_mul_left _ (ih fun i hi z hz ↦ h i (mem_insert_of_mem hi) z ?_)
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
      prod_insert (mt mem_of_mem_erase ha), mul_assoc]
    exact mul_dvd_mul_left _ hz

end Finset
