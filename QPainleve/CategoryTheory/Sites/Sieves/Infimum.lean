/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Sieves.Basic

/-! # Indexed intersections of sieves -/

public section

open CategoryTheory

/-- An arrow belongs to an indexed intersection of sieves exactly when it belongs to each sieve. -/
@[simp]
theorem CategoryTheory.Sieve.iInf_apply {C : Type*} [Category* C] {X Y : C}
    {ι : Sort*} (S : ι → Sieve X) (f : Y ⟶ X) : (⨅ i, S i) f ↔ ∀ i, S i f := by
  simp [iInf]
