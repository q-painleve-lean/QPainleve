/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-! # Rank additivity for short exact sequences of vector bundles -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {Y : Scheme.{u}}

/-- Ranks add in a short exact sequence whose outer terms are vector bundles. -/
theorem isVectorBundleOfRank_X₂_of_shortExact {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) {r s : ℕ} (hr : isVectorBundleOfRank Y r S.X₁)
    (hs : isVectorBundleOfRank Y s S.X₃) : isVectorBundleOfRank Y (r + s) S.X₂ := by
  obtain ⟨ha, ha'⟩ := isVectorBundleOfRank_iff.mp hr
  obtain ⟨hc, hc'⟩ := isVectorBundleOfRank_iff.mp hs
  exact (FiniteLocallyFreeSheaf.FixedRank.ofShortExact
    (E := ⟨⟨_, ha⟩, ha'⟩) (G := ⟨⟨_, hc⟩, hc'⟩) (M := S.X₂)
    (f := S.f) (g := S.g) (hz := S.zero) hS).isVectorBundleOfRank_obj_obj

/-- In a short exact sequence whose last two terms are bundles of
constant rank, the kernel is a bundle of the rank difference. -/
theorem isVectorBundleOfRank_X₁_of_shortExact {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) {r s : ℕ} (hr : isVectorBundleOfRank Y r S.X₂)
    (hs : isVectorBundleOfRank Y s S.X₃) : isVectorBundleOfRank Y (r - s) S.X₁ := by
  obtain ⟨hb, hr'⟩ := isVectorBundleOfRank_iff.mp hr
  obtain ⟨hc, hs'⟩ := isVectorBundleOfRank_iff.mp hs
  have ha := hS.isFiniteLocallyFree_X₁ hb hc
  refine isVectorBundleOfRank_iff.mpr ⟨ha, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr ?_⟩
  intro x
  rw [← (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp hr' x,
    ← (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp hs' x,
    FiniteLocallyFreeSheaf.rank_apply_of_shortExact (E := ⟨_, ha⟩)
      (F := ⟨_, hb⟩) (G := ⟨_, hc⟩) (f := S.f) (g := S.g) (hz := S.zero) hS,
    Nat.add_sub_cancel]

end AlgebraicGeometry.Scheme.Modules
