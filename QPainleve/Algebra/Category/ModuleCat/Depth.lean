/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.RegularLocalRing.AuslanderBuchsbaum.Basic

/-! # Projective dimension and depth on regular local surfaces -/

public section

open CategoryTheory

universe u

namespace ModuleCat

/-- On a regular local surface, projective dimension at most one is equivalent
to positive depth, also for the zero module. -/
theorem hasProjectiveDimensionLE_one_iff_depth_pos {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M]
    (hd : ringKrullDim R = 2) :
    HasProjectiveDimensionLE M 1 ↔ 0 < IsLocalRing.depth M := by
  cases subsingleton_or_nontrivial M with
  | inl h =>
    rw [IsLocalRing.depth_eq_top_of_subsingleton, ← projectiveDimension_le_iff,
      (projectiveDimension_eq_bot_iff M).mpr (isZero_iff_subsingleton.mpr h)]
    simp
  | inr h =>
    have he := M.projectiveDimension_add_depth_eq_ringKrullDim
    rw [hd] at he
    rw [← projectiveDimension_le_iff, Nat.cast_one]
    constructor
    · intro hp
      by_contra! hz
      rw [nonpos_iff_eq_zero.mp hz, WithBot.coe_zero, add_zero] at he
      rw [he] at hp
      exact (by decide : ¬(2 : WithBot ℕ∞) ≤ 1) hp
    · intro hz
      refine ENat.WithBot.add_le_add_one_right_iff.mp ?_
      calc
        _ ≤ projectiveDimension M + (IsLocalRing.depth M : WithBot ℕ∞) := by
          gcongr
          exact_mod_cast (Order.one_le_iff_pos.mpr hz)
        _ = 1 + 1 := he.trans one_add_one_eq_two.symm

end ModuleCat
