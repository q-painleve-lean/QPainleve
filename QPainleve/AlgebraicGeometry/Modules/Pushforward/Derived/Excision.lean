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

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v' w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} Y.Modules]
    (f : X ⟶ Y)

section

variable {U V : X.Opens}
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
  exact isZero_homology_restrict_iff_of_isZero_restrict hUV hU n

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

end

/-- A complex recovered by derived direct image from a relatively affine open
is zero exactly when its pushforward to the base is zero. -/
theorem isZero_totalDirectImage_iff_of_isIso_derivedRestrictAdjunction_unit_app
    {W : Scheme.{u}} [HasDerivedCategory.{w} W.Modules] (j : W ⟶ X)
    [IsOpenImmersion j] [IsAffineHom (j ≫ f)]
    {K : DerivedCategory X.Modules} (h : IsIso (j.derivedRestrictAdjunction.unit.app K))
    (hK : DQCoh W (j.derivedRestrict.obj K)) :
    IsZero (f.totalDirectImage.obj K) ↔ IsZero K := by
  let e := asIso (j.derivedRestrictAdjunction.unit.app K)
  let a := f.totalDirectImage.mapIso e ≪≫
    ((j.totalDirectImageCompIsoOfIsOpenImmersion f).app _).symm
  refine ⟨fun hz ↦ ?_, fun hz ↦ f.totalDirectImage.map_isZero hz⟩
  have hu := ((j ≫ f).isZero_totalDirectImage_iff hK).mp (a.isZero_iff.mp hz)
  exact (j.totalDirectImage.map_isZero hu).of_iso e

variable {U V : X.Opens} [HasDerivedCategory.{w} U.toScheme.Modules]
    [HasDerivedCategory.{w} V.toScheme.Modules] (hUV : U ⊔ V = ⊤)
    [IsAffineHom (V.ι ≫ f)]

include hUV

/-- If a complex vanishes on one open and has quasi-coherent cohomology on the
other, which is affine over the base, its direct image detects its vanishing. -/
theorem isZero_totalDirectImage_iff_of_isZero_restrict
    {K : DerivedCategory X.Modules} (hU : IsZero (U.ι.derivedRestrict.obj K))
    (hV : DQCoh V.toScheme (V.ι.derivedRestrict.obj K)) :
    IsZero (f.totalDirectImage.obj K) ↔ IsZero K := by
  simp only [isZero_iff_forall_isZero_homologyFunctor_obj,
    f.isZero_homology_totalDirectImage_iff_of_isZero_restrict hUV hU hV]

/-- A map already invertible over one open is an isomorphism if and only if its
derived direct image is, provided the other open is affine over the base and
the two complexes have quasi-coherent cohomology there. -/
theorem isIso_totalDirectImage_map_iff_of_isIso_restrict
    {K L : DerivedCategory X.Modules} (g : K ⟶ L) (hU : IsIso (U.ι.derivedRestrict.map g))
    (hK : DQCoh V.toScheme (V.ι.derivedRestrict.obj K))
    (hL : DQCoh V.toScheme (V.ι.derivedRestrict.obj L)) :
    IsIso (f.totalDirectImage.map g) ↔ IsIso g := by
  obtain ⟨Z, a, b, hT⟩ := distinguished_cocone_triangle g
  have hV := V.ι.derivedRestrict.map_distinguished _ hT
  have hZ := (DQCoh V.toScheme).ext_of_isTriangulatedClosed₃ _ hV hK hL
  have hz : IsZero (U.ι.derivedRestrict.obj Z) :=
    (Triangle.isZero₃_iff_isIso₁ _ (U.ι.derivedRestrict.map_distinguished _ hT)).mpr hU
  exact (Triangle.isZero₃_iff_isIso₁ _ (f.totalDirectImage.map_distinguished _ hT)).symm.trans
    ((f.isZero_totalDirectImage_iff_of_isZero_restrict hUV hz hZ).trans
      (Triangle.isZero₃_iff_isIso₁ _ hT))

end AlgebraicGeometry.Scheme.Hom
