/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Coprime.Basic

/-!
# Solving two compatible scalar equations
-/

public section

variable {R : Type*} [CommSemiring R] {a b : R}

/-- A pair of scalar multiples of coprime elements determines the common
multiplier uniquely, with existence detected by a single cross product. -/
theorem IsCoprime.existsUnique_mul_eq_pair_iff (h : IsCoprime a b) (x y : R) :
    (∃! z, a * z = x ∧ b * z = y) ↔ a * y = b * x := by
  obtain ⟨s, t, hst⟩ := h
  constructor
  · rintro ⟨z, ⟨rfl, rfl⟩, -⟩
    exact mul_left_comm _ _ _
  · intro he
    refine ⟨s * x + t * y, ⟨?_, ?_⟩, ?_⟩
    · rw [mul_add, mul_left_comm a, mul_left_comm a t, he, ← mul_assoc, ← mul_assoc,
        ← add_mul, hst, one_mul]
    · rw [mul_add, mul_left_comm b, mul_left_comm b t, ← he, ← mul_assoc, ← mul_assoc,
        ← add_mul, hst, one_mul]
    · rintro z ⟨rfl, rfl⟩
      rw [← mul_assoc, ← mul_assoc, ← add_mul, hst, one_mul]
