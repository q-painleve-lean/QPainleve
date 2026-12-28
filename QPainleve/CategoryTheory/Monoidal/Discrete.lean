/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braiding of discrete additive weights
-/

public section

namespace CategoryTheory.Discrete

/-- The braiding on additive weights is the one on multiplicative weights after
changing notation. Both monoidal structures agree definitionally. -/
instance addBraided (M : Type*) [AddCommMonoid M] : BraidedCategory (Discrete M) :=
  inferInstanceAs (BraidedCategory (Discrete (Multiplicative M)))

end CategoryTheory.Discrete
