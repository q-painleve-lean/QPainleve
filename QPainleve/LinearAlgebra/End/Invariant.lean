/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Set.Function

/-! # Invariance under powers of invertible endomorphisms -/

public section

/-- If the inverse power maps the target into the source, the forward power
maps the source onto the target in the sense of `Set.SurjOn`. -/
theorem Module.End.surjOn_zpow_of_mapsTo_neg {R W : Type*} [Semiring R]
    [AddCommMonoid W] [Module R W] {S T : Set W} {k : ℤ} {u : (Module.End R W)ˣ}
    (h : Set.MapsTo (u ^ (-k)).val T S) : Set.SurjOn (u ^ k).val S T := by
  refine Set.RightInvOn.surjOn ?_ h
  intro w _
  change u ^ k • (u ^ (-k) • w) = w
  rw [zpow_neg, smul_inv_smul]
