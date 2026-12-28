/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

/-! # Rank of a tensor product of vector bundles -/

public section

open CategoryTheory MonoidalCategory TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {L M : Y.Modules}

/-- Tensoring vector bundles multiplies their prescribed ranks. -/
theorem isVectorBundleOfRank_tensor {r s : ℕ} (hL : isVectorBundleOfRank Y r L)
    (hM : isVectorBundleOfRank Y s M) : isVectorBundleOfRank Y (r * s) (L ⊗ M) := by
  obtain ⟨hl, hr⟩ := isVectorBundleOfRank_iff.mp hL
  obtain ⟨hm, hs⟩ := isVectorBundleOfRank_iff.mp hM
  let A : FiniteLocallyFreeSheaf.FixedRank Y r := ⟨⟨L, hl⟩, hr⟩
  let B : FiniteLocallyFreeSheaf.FixedRank Y s := ⟨⟨M, hm⟩, hs⟩
  simpa only [FiniteLocallyFreeSheaf.FixedRank.tensor_obj_obj] using
    (A.tensor B).isVectorBundleOfRank_obj_obj

end AlgebraicGeometry.Scheme.Modules
