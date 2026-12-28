/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.Order

/-! # Uniform lower bounds for finite families of integers -/

public section

/-- All members of a finite family of integers lie above a common nonpositive bound. -/
theorem Int.exists_uniform_lower {I : Type*} [Finite I] (c : I → ℤ) :
    ∃ n : ℕ, (fun _ ↦ -(n : ℤ)) ≤ c := by
  obtain ⟨b, hb⟩ := Finite.exists_ge c
  refine ⟨(-b).toNat, fun i ↦ ?_⟩
  have := hb i
  dsimp
  omega
