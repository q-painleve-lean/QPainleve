/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Excision

/-! # Joint detection by restriction and derived direct image -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v' w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} Y.Modules]
    (f : X ⟶ Y)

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
