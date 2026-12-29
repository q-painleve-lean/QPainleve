/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Affine.Basic
import QPainleve.AlgebraicGeometry.Modules.Restriction.Homology
import QPainleve.AlgebraicGeometry.Modules.Restriction.Unit

/-! # Derived direct image computed on an open containing the support -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v' w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} Y.Modules]
    (f : X ⟶ Y) {U V : X.Opens}
    [HasDerivedCategory.{w} U.toScheme.Modules] [HasDerivedCategory.{w} V.toScheme.Modules]
    (hUV : U ⊔ V = ⊤) {K : DerivedCategory X.Modules} (hU : IsZero (U.ι.derivedRestrict.obj K))

include hUV hU

/-- Excision along the second open of a cover in the derived category. -/
theorem nonempty_totalDirectImage_iso_of_isZero_restrict :
    Nonempty (f.totalDirectImage.obj K ≅
      (V.ι ≫ f).totalDirectImage.obj (V.ι.derivedRestrict.obj K)) := by
  have := Scheme.isIso_derivedRestrictAdjunction_unit_app_of_isZero hUV hU
  exact ⟨f.totalDirectImage.mapIso (asIso (V.ι.derivedRestrictAdjunction.unit.app K)) ≪≫
    ((V.ι.totalDirectImageCompIsoOfIsOpenImmersion f).app _).symm⟩

variable [IsAffineHom (V.ι ≫ f)]
    (hV : DQCoh V.toScheme (V.ι.derivedRestrict.obj K))

include hV

/-- An affine neighborhood over the base suffices to detect vanishing
in any individual degree. -/
theorem isZero_homology_totalDirectImage_iff_of_isZero_restrict (n : ℤ) :
    IsZero ((homologyFunctor Y.Modules n).obj (f.totalDirectImage.obj K)) ↔
      IsZero ((homologyFunctor X.Modules n).obj K) := by
  obtain ⟨e⟩ := f.nonempty_totalDirectImage_iso_of_isZero_restrict hUV hU
  rw [((homologyFunctor Y.Modules n).mapIso e).isZero_iff,
    (V.ι ≫ f).isZero_homology_totalDirectImage_iff hV]
  let A : Bool → X.Opens := fun b ↦ bif b then U else V
  let (b : Bool) : HasDerivedCategory.{w} (A b).toScheme.Modules := by
    cases b <;> assumption
  rw [Scheme.Modules.isZero_homology_iff_of_iSup_eq_top A (by simpa [A, iSup_bool_eq] using hUV)]
  refine ⟨fun hz b ↦ ?_, fun h ↦ h false⟩
  cases b
  · exact hz
  · exact (homologyFunctor U.toScheme.Modules n).map_isZero hU

/-- Compute cohomology on the ambient scheme using an open that is
affine over the base, without a quasi-compactness condition on the open immersion. -/
theorem nonempty_homology_totalDirectImage_iso_of_isZero_restrict (n : ℤ) :
    Nonempty ((homologyFunctor Y.Modules n).obj (f.totalDirectImage.obj K) ≅
      (pushforward f).obj ((homologyFunctor X.Modules n).obj K)) := by
  obtain ⟨e⟩ := f.nonempty_totalDirectImage_iso_of_isZero_restrict hUV hU
  obtain ⟨d⟩ := (V.ι ≫ f).nonempty_homology_totalDirectImage_iso hV n
  let M := (homologyFunctor X.Modules n).obj K
  have hz : IsZero (M.restrict U.ι) :=
    ((homologyFunctor U.toScheme.Modules n).map_isZero hU).of_iso
      (((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategoryCompHomologyFunctorIso n).app K).symm
  have := isIso_restrictAdjunction_unit_app_of_isZero hUV hz
  let a := asIso ((restrictAdjunction V.ι).unit.app M)
  let b := ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategoryCompHomologyFunctorIso n).app K
  exact ⟨(homologyFunctor Y.Modules n).mapIso e ≪≫ d ≪≫ (pushforward (V.ι ≫ f)).mapIso b ≪≫
    ((pushforwardComp V.ι f).app _).symm ≪≫ (pushforward f).mapIso a.symm⟩

end AlgebraicGeometry.Scheme.Hom
