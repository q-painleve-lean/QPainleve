/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Zero
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Affine

/-! # Direct images from a cover by two affine opens -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (M : X.Modules) [M.IsQuasicoherent] [Subsingleton (Cohomology M 1)]
  {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
  (hI : IsAffineOpen (U ⊓ V)) (hc : U ⊔ V = ⊤)

include hU hV hI hc

/-- Finitely presented sections of a base-flat sheaf with vanishing
first cohomology give a vector bundle on the affine base. -/
theorem isFiniteLocallyFree_pushforward_of_subsingleton_cohomology_one
    (hM : M.IsFlatOver (X ↘ Spec (.of R))) [Module.FinitePresentation R (Cohomology M 0)] :
    isFiniteLocallyFree (Spec (.of R)) ((pushforward (X ↘ Spec (.of R))).obj M) := by
  have : CompactSpace X := by
    constructor
    simpa only [← TopologicalSpace.Opens.coe_sup, hc, TopologicalSpace.Opens.coe_top] using
      hU.isCompact.union hV.isCompact
  have := Scheme.quasiSeparatedSpace_of_two_affine_opens hU hV hI.isCompact hc
  have hf {W : X.Opens} (hw : IsAffineOpen W) :
      Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (Opposite.op W)) :=
    flat_sections_of_flat_stalk R M hw fun x ↦ (isFlatOver_over_iff R M).mp hM x
  have := hf hU
  have := hf hV
  have := hf hI
  have := flat_cohomology_zero_of_subsingleton_cohomology_one (R := R) M U V hc
  rw [← (isFiniteLocallyFree _).prop_iff_of_iso
    ((X ↘ Spec (.of R)).higherDirectImageZeroIso.app M),
    isFiniteLocallyFree_higherDirectImage_Spec_iff]
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

/-- If sections on the overlap are flat and first cohomology vanishes,
the direct image comparison on any affine change of base is invertible. -/
theorem isIso_pushforwardBaseChange_of_subsingleton_cohomology_one
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (Opposite.op (U ⊓ V)))]
    {S : Type u} [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    IsIso ((pushforwardBaseChange H.toCommSq).app M) := by
  have : CompactSpace X := by
    constructor
    simpa only [← TopologicalSpace.Opens.coe_sup, hc, TopologicalSpace.Opens.coe_top] using
      hU.isCompact.union hV.isCompact
  have := Scheme.quasiSeparatedSpace_of_two_affine_opens hU hV hI.isCompact hc
  have : QuasiCompact (Y ↘ Spec (.of S)) :=
    MorphismProperty.of_isPullback H inferInstance
  have : QuasiSeparated (Y ↘ Spec (.of S)) :=
    MorphismProperty.of_isPullback H inferInstance
  rw [← H.toCommSq.isIso_higherDirectImageBaseChange_zero_app_iff,
    H.toCommSq.isIso_higherDirectImageBaseChange_app_iff_bijective_cohomologyBaseChange]
  exact bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one H M hU hV hI hc

end AlgebraicGeometry.Scheme.Modules
