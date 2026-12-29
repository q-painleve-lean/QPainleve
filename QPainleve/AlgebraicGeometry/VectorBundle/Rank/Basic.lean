/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Zero

/-! # Determining the rank of a vector bundle -/

public section

open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {M : Y.Modules}

/-- Over a nonempty scheme the rank of a vector bundle is unique. -/
theorem eq_of_isVectorBundleOfRank [Nonempty Y] {r s : ℕ}
    (hr : isVectorBundleOfRank Y r M) (hs : isVectorBundleOfRank Y s M) : r = s := by
  obtain ⟨x⟩ := ‹Nonempty Y›
  exact ((FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp
    (isVectorBundleOfRank_iff.mp hr).choose_spec x).symm.trans
      ((FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp
        (isVectorBundleOfRank_iff.mp hs).choose_spec x)

/-- Recover a prescribed bundle rank from its difference with a known rank.
The numerical witness is needed only on a nonempty scheme. -/
theorem isVectorBundleOfRank_of_exists_sub_eq {N : Y.Modules} {r : ℤ} {k : ℕ}
    (h : Nonempty Y → ∃ n : ℕ, isVectorBundleOfRank Y n N ∧ (n : ℤ) - k = r) :
    isVectorBundleOfRank Y (r + (k : ℤ)).toNat N := by
  cases isEmpty_or_nonempty Y with
  | inl he => exact isVectorBundleOfRank_of_isEmpty
  | inr hne =>
    obtain ⟨n, hn, he⟩ := h hne
    convert hn using 1
    omega

end AlgebraicGeometry.Scheme.Modules
