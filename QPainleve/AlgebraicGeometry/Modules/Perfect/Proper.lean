/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Coherent
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Regular
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Coherent
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Derived.BaseChange

/-! # Perfect direct images for proper morphisms with regular base along the centre -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- The direct image along an isomorphism preserves perfection by restriction along
the inverse. -/
theorem isPerfect_totalDirectImage_of_isIso [IsIso f]
    {K : DerivedCategory X.Modules} (hK : isPerfect X K) :
    isPerfect Y (f.totalDirectImage.obj K) := by
  let e := (derivedRestrictEquivalence (asIso f)).toAdjunction.rightAdjointUniq
    f.derivedRestrictAdjunction
  exact (isPerfect Y).prop_of_iso (e.app K) (isPerfect_derivedRestrict (inv f) hK)

/-- Proper direct image preserves perfection when the target is locally Noetherian
and regular at every point outside the isomorphism locus. The target may be singular
on the isomorphism locus and its dimension need not be bounded. -/
theorem isPerfect_totalDirectImage_of_isProper_of_isRegularLocalRing [IsProper f]
    [IsLocallyNoetherian Y] (hr : ∀ y ∈ f.centre, IsRegularLocalRing (Y.presheaf.stalk y))
    {K : DerivedCategory X.Modules} (hK : isPerfect X K) :
    isPerfect Y (f.totalDirectImage.obj K) := by
  apply isPerfect_of_locally_derivedRestrict
  intro y
  by_cases hy : y ∈ f.isoLocus
  · let U := f.isoLocus
    let := HasDerivedCategory.standard U.toScheme.Modules
    let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
    refine ⟨_, U.ι, inferInstance, by rwa [Scheme.Opens.opensRange_ι], ?_⟩
    exact (isPerfect U).prop_of_iso ((f.restrictTotalDirectImageIso U).symm.app K)
      ((f ∣_ U).isPerfect_totalDirectImage_of_isIso (isPerfect_derivedRestrict _ hK))
  obtain ⟨U, hU, hyU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  have : IsAffine U := hU
  have : IsNoetherian U := {}
  have := isNoetherian_of_finiteType (f ∣_ U)
  have hc : DCohBounded U (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K)) :=
    (DCohBounded U).prop_of_iso ((f.restrictTotalDirectImageIso U).symm.app K)
      ((f ∣_ U).totalDirectImage_mem_DCohBounded
        (DCohBounded.of_isPerfect_of_isCompact_cohomologySupport
          (isPerfect_derivedRestrict _ hK) (TopologicalSpace.NoetherianSpace.isCompact _)))
  let z : U.toScheme := ⟨y, hyU⟩
  have := (isRegularLocalRing_stalk_iff_of_isOpenImmersion U.ι z).mp (hr y (by rwa [centre_def]))
  have ht : IsAffineOpen (⊤ : U.toScheme.Opens) := isAffineOpen_top _
  have := IsLocallyNoetherian.component_noetherian ⟨_, ht⟩
  obtain ⟨s, hz, hP⟩ := exists_isPerfect_derivedRestrict_of_isRegularLocalRing hc ht
    (TopologicalSpace.Opens.mem_top z)
  let V := U.toScheme.basicOpen s
  have hV : IsAffineOpen V := ht.basicOpen s
  let := HasDerivedCategory.standard (Spec Γ(U.toScheme, V)).Modules
  have := hV.isOpenImmersion_fromSpec
  have hmem : z ∈ hV.fromSpec.opensRange := by rwa [hV.opensRange_fromSpec]
  obtain ⟨p, hp⟩ := hmem
  refine ⟨_, hV.fromSpec ≫ U.ι, inferInstance, ⟨p, ?_⟩, ?_⟩
  · exact congrArg U.ι hp
  · exact (isPerfect _).prop_of_iso ((hV.fromSpec.derivedRestrictComp U.ι _ rfl).app _) hP

end AlgebraicGeometry.Scheme.Hom
