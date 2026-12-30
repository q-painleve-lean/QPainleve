/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Coherent.Basic
import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Pullback

/-! # Derived pullback of the single-bundle locus for locally bounded coherent complexes -/

public section

open CategoryTheory DerivedCategory TauCeti.AlgebraicGeometry.Coherent

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

/-- Bounded coherent cohomology near each image point suffices for arbitrary
base change of the single-bundle locus. No condition is imposed on the source
or on the cohomology of the pullback. -/
@[simp]
theorem singleVectorBundleLocus_derivedPullback_of_exists_DCohBounded
    {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    {K : DerivedCategory X.Modules} (n : ℤ) (r : ℕ) (f : Y ⟶ X)
    (hK : ∀ y : Y, ∃ U : X.Opens, f y ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      DCohBounded U (U.ι.derivedRestrict.obj K)) :
    singleVectorBundleLocus (f.derivedPullback.obj K) n r =
      f ⁻¹ᵁ singleVectorBundleLocus K n r := by
  refine le_antisymm ?_ (preimage_singleVectorBundleLocus_le_derivedPullback n r f)
  intro y hy
  apply (mem_singleVectorBundleLocus_iff_residueHomologyRank_of_exists_DCohBounded
    n r (f y) (hK y)).mpr
  simpa only [residueHomologyRank_derivedPullback] using
    residueHomologyRank_of_mem_singleVectorBundleLocus hy

end AlgebraicGeometry.Scheme.Modules
