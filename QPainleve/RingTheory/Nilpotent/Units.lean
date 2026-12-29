/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Basic

/-! # Unit differences under nilpotent perturbations -/

public section

/-- Perturbing one endpoint of a unit difference by a nilpotent
preserves the unit difference. -/
theorem IsNilpotent.isUnit_sub_of_isUnit_sub {R : Type*} [CommRing R] {x y z : R}
    (hn : IsNilpotent (x - y)) (hu : IsUnit (y - z)) : IsUnit (x - z) := by
  rw [← sub_add_sub_cancel x y z]
  exact hn.isUnit_add_right_of_commute hu (Commute.all _ _)
