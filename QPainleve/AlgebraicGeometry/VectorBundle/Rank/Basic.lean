/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

/-! # Uniqueness of the rank of a vector bundle -/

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

end AlgebraicGeometry.Scheme.Modules
