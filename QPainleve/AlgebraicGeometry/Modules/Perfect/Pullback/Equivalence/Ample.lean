/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Basic
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Equivalence.Basic

/-! # Equivalence onto the thick subcategory of perfect pullbacks -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v

namespace AlgebraicGeometry.Scheme.Hom
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{u} Y.Modules]
    [IsLocallyNoetherian Y] {H : InvertibleSheaf Y} (hH : (LineBundleClass.mk H).IsAmple)
    (h : IsIso (f.derivedPullbackAdj.unit.app ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules))))

local notation "B" => ObjectProperty.triangEnvelope (ofObj fun L : InvertibleSheaf Y ↦
  Functor.obj (singleFunctor (Scheme.Modules X) 0)
    (ObjectProperty.FullSubcategory.obj (Functor.obj (InvertibleSheaf.pullback f) L)))

/-- Derived pullback and total direct image identify perfect complexes on the base
with the thick envelope of the pulled-back line bundles. -/
noncomputable def perfectEquivalenceTriangEnvelopePullback :
    (isPerfect Y).FullSubcategory ≌ (B).FullSubcategory :=
  f.perfectEquivalenceMapDerivedPullback h _
    (f.map_isPerfect_derivedPullback_eq hH h)

local notation "E" => perfectEquivalenceTriangEnvelopePullback f hH h

@[simp]
lemma perfectEquivalenceTriangEnvelopePullback_functor_comp_ι :
    (E).functor ⋙ (B).ι = ObjectProperty.ι (isPerfect Y) ⋙ f.derivedPullback := by
  exact f.perfectEquivalenceMapDerivedPullback_functor_comp_ι h _
    (f.map_isPerfect_derivedPullback_eq hH h)

@[simp]
lemma perfectEquivalenceTriangEnvelopePullback_inverse_comp_ι :
    (E).inverse ⋙ ObjectProperty.ι (isPerfect Y) = (B).ι ⋙ f.totalDirectImage := by
  exact f.perfectEquivalenceMapDerivedPullback_inverse_comp_ι h _
    (f.map_isPerfect_derivedPullback_eq hH h)

@[simp]
lemma perfectEquivalenceTriangEnvelopePullback_functor_obj_obj
    (V : ObjectProperty.FullSubcategory (isPerfect Y)) :
    ((E).functor.obj V).obj = f.derivedPullback.obj V.obj := by
  exact f.perfectEquivalenceMapDerivedPullback_functor_obj_obj h _
    (f.map_isPerfect_derivedPullback_eq hH h) _

@[reassoc]
lemma perfectEquivalenceTriangEnvelopePullback_functor_map_hom
    {V V' : ObjectProperty.FullSubcategory (isPerfect Y)} (φ : V ⟶ V') :
    ((E).functor.map φ).hom =
      eqToHom (by simp) ≫ f.derivedPullback.map φ.hom ≫ eqToHom (by simp) := by
  exact f.perfectEquivalenceMapDerivedPullback_functor_map_hom h _
    (f.map_isPerfect_derivedPullback_eq hH h) _

@[simp]
lemma perfectEquivalenceTriangEnvelopePullback_inverse_obj_obj (K : (B).FullSubcategory) :
    ((E).inverse.obj K).obj = f.totalDirectImage.obj K.obj := by
  exact f.perfectEquivalenceMapDerivedPullback_inverse_obj_obj h _
    (f.map_isPerfect_derivedPullback_eq hH h) _

@[reassoc]
lemma perfectEquivalenceTriangEnvelopePullback_inverse_map_hom
    {K K' : (B).FullSubcategory} (φ : K ⟶ K') :
    ((E).inverse.map φ).hom =
      eqToHom (by simp) ≫ f.totalDirectImage.map φ.hom ≫ eqToHom (by simp) := by
  exact f.perfectEquivalenceMapDerivedPullback_inverse_map_hom h _
    (f.map_isPerfect_derivedPullback_eq hH h) _

@[reassoc]
lemma perfectEquivalenceTriangEnvelopePullback_unitIso_hom_app_hom
    (V : ObjectProperty.FullSubcategory (isPerfect Y)) :
    ((E).unitIso.hom.app V).hom =
      f.derivedPullbackAdj.unit.app V.obj ≫ eqToHom (by simp) := by
  exact f.perfectEquivalenceMapDerivedPullback_unitIso_hom_app_hom h _
    (f.map_isPerfect_derivedPullback_eq hH h) _

@[reassoc]
lemma perfectEquivalenceTriangEnvelopePullback_counitIso_hom_app_hom
    (K : (B).FullSubcategory) :
    ((E).counitIso.hom.app K).hom =
      eqToHom (by simp) ≫ f.derivedPullbackAdj.counit.app K.obj := by
  exact f.perfectEquivalenceMapDerivedPullback_counitIso_hom_app_hom h _
    (f.map_isPerfect_derivedPullback_eq hH h) _

@[reassoc]
lemma perfectEquivalenceTriangEnvelopePullback_unitIso_inv_app_hom
    (V : (isPerfect Y).FullSubcategory) :
    have := (NatTrans.isoLocus_iff _ _).mp
      (f.isPerfect_le_isoLocus_derivedPullbackAdj_unit_iff.mpr h _ V.property)
    ((E).unitIso.inv.app V).hom =
      eqToHom (by simp) ≫ inv (f.derivedPullbackAdj.unit.app V.obj) := by
  exact f.perfectEquivalenceMapDerivedPullback_unitIso_inv_app_hom h _
    (f.map_isPerfect_derivedPullback_eq hH h) _

@[reassoc]
lemma perfectEquivalenceTriangEnvelopePullback_counitIso_inv_app_hom
    (K : (B).FullSubcategory) :
    have := ((f.triangEnvelope_pullback_iff hH h _).mp K.property).2
    ((E).counitIso.inv.app K).hom =
      inv (f.derivedPullbackAdj.counit.app K.obj) ≫ eqToHom (by simp) := by
  exact f.perfectEquivalenceMapDerivedPullback_counitIso_inv_app_hom h _
    (f.map_isPerfect_derivedPullback_eq hH h) _

end AlgebraicGeometry.Scheme.Hom
