/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Logic.Equiv.Defs

/-! # Unique lifts through equivalences with subtypes -/

public section

/-- A point lifts uniquely along the composite of an equivalence with a
subtype inclusion precisely when it satisfies the defining predicate. -/
theorem Equiv.existsUnique_val_eq_iff {α β : Type*} {p : β → Prop}
    (e : α ≃ Subtype p) (b : β) : (∃! a, (e a).val = b) ↔ p b := by
  rw [e.existsUnique_congr_right (q := fun a ↦ a.val = b),
    Subtype.val_injective.existsUnique_iff_exists]
  simp
