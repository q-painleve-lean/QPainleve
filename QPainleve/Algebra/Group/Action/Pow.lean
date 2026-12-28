/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Group.Action.Pow

/-! # Equivariant transport of ordered powers -/

public section

namespace MulAction

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    {f : X → Y} {z F : G} {z' F' : H}

/-- Intertwining both generators intertwines every ordered monomial. -/
theorem apply_ordered_smul (hz : ∀ x, f (z • x) = z' • f x)
    (hf : ∀ x, f (F • x) = F' • f x) (i j : ℤ) (x : X) :
    f ((z ^ i * F ^ j) • x) = (z' ^ i * F' ^ j) • f x := by
  rw [mul_smul, TauCeti.apply_zpow_smul hz, TauCeti.apply_zpow_smul hf, mul_smul]

end MulAction
