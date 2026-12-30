/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Coherent.Pullback
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.ProperRestriction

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
        if i = n then (r : Cardinal) else 0 :=
  mem_singleVectorBundleLocus_iff_residueHomologyRank_of_exists_DCohBounded n r s
    (f.exists_derivedRestrict_totalDirectImage_mem_DCohBounded hK s)

/-- Formation of this locus commutes with arbitrary derived pullback on
the base, even to a non-Noetherian scheme. -/
@[simp]
theorem singleVectorBundleLocus_derivedPullback_totalDirectImage
    {T : Scheme.{u}} [HasDerivedCategory.{w'} T.Modules] (g : T ⟶ S) :
    singleVectorBundleLocus (g.derivedPullback.obj (f.totalDirectImage.obj K)) n r =
      g ⁻¹ᵁ singleVectorBundleLocus (f.totalDirectImage.obj K) n r :=
  singleVectorBundleLocus_derivedPullback_of_exists_DCohBounded n r g
    fun t ↦ f.exists_derivedRestrict_totalDirectImage_mem_DCohBounded hK (g t)

end AlgebraicGeometry.Scheme.Hom
