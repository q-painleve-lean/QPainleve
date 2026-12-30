/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Coherent
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Coherent.Basic
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Derived.BaseChange

/-! # Local boundedness of proper direct images -/

public section

open CategoryTheory DerivedCategory AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v w w'

namespace AlgebraicGeometry.Scheme.Hom

/-- The direct image of a perfect complex has bounded coherent cohomology
on each Noetherian open over which the morphism is proper. -/
theorem derivedRestrict_totalDirectImage_mem_DCohBounded
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    {K : DerivedCategory X.Modules} (hK : isPerfect X K) (U : Y.Opens)
    [IsProper (f ∣_ U)] [IsLocallyNoetherian U.toScheme] [CompactSpace U]
    [HasDerivedCategory.{w'} U.toScheme.Modules] :
    DCohBounded U (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K)) := by
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  have : IsNoetherian U := {}
  have := isNoetherian_of_finiteType (f ∣_ U)
  exact (DCohBounded U).prop_of_iso ((f.restrictTotalDirectImageIso U).symm.app K)
    ((f ∣_ U).totalDirectImage_mem_DCohBounded
      (DCohBounded.of_isPerfect_of_isCompact_cohomologySupport
        (isPerfect_derivedRestrict _ hK) (TopologicalSpace.NoetherianSpace.isCompact _)))

/-- Proper direct images of perfect complexes have locally bounded coherent
cohomology on a locally Noetherian base, even at singular points. -/
theorem exists_derivedRestrict_totalDirectImage_mem_DCohBounded
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y]
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    {K : DerivedCategory X.Modules} (hK : isPerfect X K) (y : Y) :
    ∃ U : Y.Opens, y ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      DCohBounded U (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K)) := by
  obtain ⟨U, hU, hy, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  let := HasDerivedCategory.standard U.toScheme.Modules
  have : IsAffine U := hU
  exact ⟨U, hy, f.derivedRestrict_totalDirectImage_mem_DCohBounded hK U⟩

end AlgebraicGeometry.Scheme.Hom
