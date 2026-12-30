/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Coherent
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.ProperRestriction
import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Pullback

/-! # The single-bundle locus of a proper direct image -/

public section

open CategoryTheory DerivedCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u v w w'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S]
    (n : ℤ) (r : ℕ) {K : DerivedCategory X.Modules} (hK : isPerfect X K)

include hK

/-- On a locally Noetherian base, derived residue ranks recognize shifted
bundles in the direct image of a perfect complex under a proper morphism.
The test takes the derived fibre of the direct image. It does not assert
that direct image commutes with restriction to the scheme-theoretic fibre. -/
theorem mem_singleVectorBundleLocus_totalDirectImage_iff (s : S) :
    s ∈ singleVectorBundleLocus (f.totalDirectImage.obj K) n r ↔
      ∀ i, residueHomologyRank (f.totalDirectImage.obj K) s i =
        if i = n then (r : Cardinal) else 0 := by
  obtain ⟨U, hU, hs, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top s)
  let := HasDerivedCategory.standard U.toScheme.Modules
  have : IsAffine U := hU
  have hc := f.derivedRestrict_totalDirectImage_mem_DCohBounded hK U
  have e := mem_singleVectorBundleLocus_iff_residueHomologyRank_of_DCohBounded n r hc ⟨s, hs⟩
  rw [singleVectorBundleLocus_derivedRestrict] at e
  refine e.trans (forall_congr' fun i ↦ ?_)
  exact Iff.of_eq (congrArg (· = if i = n then (r : Cardinal) else 0)
    (residueHomologyRank_derivedRestrict (K := f.totalDirectImage.obj K) U.ι ⟨s, hs⟩ i))

/-- Formation of this locus commutes with arbitrary derived pullback on
the base, even to a non-Noetherian scheme. -/
@[simp]
theorem singleVectorBundleLocus_derivedPullback_totalDirectImage
    {T : Scheme.{u}} [HasDerivedCategory.{w'} T.Modules] (g : T ⟶ S) :
    singleVectorBundleLocus (g.derivedPullback.obj (f.totalDirectImage.obj K)) n r =
      g ⁻¹ᵁ singleVectorBundleLocus (f.totalDirectImage.obj K) n r := by
  refine le_antisymm ?_ (preimage_singleVectorBundleLocus_le_derivedPullback n r g)
  intro t ht
  apply (f.mem_singleVectorBundleLocus_totalDirectImage_iff n r hK (g t)).mpr
  simpa only [residueHomologyRank_derivedPullback] using
    residueHomologyRank_of_mem_singleVectorBundleLocus ht

end AlgebraicGeometry.Scheme.Hom
