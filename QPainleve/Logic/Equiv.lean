/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import Mathlib.Logic.Equiv.Defs

/-! # Unique reconstruction along an equivalence with a subtype -/

public section

/-- A value admits a unique representative under a parametrization
of a subtype exactly when it satisfies the defining predicate. -/
theorem Equiv.existsUnique_val_eq_iff {X Y : Type*} {P : X → Prop}
    (e : Y ≃ {x // P x}) (x : X) : (∃! y, (e y).val = x) ↔ P x := by
  constructor
  · rintro ⟨y, rfl, _⟩
    exact (e y).property
  · intro hx
    simpa only [Subtype.ext_iff] using e.bijective.existsUnique ⟨x, hx⟩
