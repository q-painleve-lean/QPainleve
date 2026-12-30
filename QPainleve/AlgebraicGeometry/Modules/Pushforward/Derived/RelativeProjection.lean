/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.ProjectionFormula

/-! # The projection formula over a common base and along a section -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry

universe u v w

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X Y S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    (f : X ⟶ Y)

/-- Transport the projection formula along an identification of a family of
coefficients on the source with pullbacks of coefficients on the target. -/
def totalDirectImageTensorLeftIsoOfIso {C : Type*} [Category* C]
    {A : C ⥤ FiniteLocallyFreeSheaf Y} {B : C ⥤ FiniteLocallyFreeSheaf X}
    (e : A ⋙ pullback f ≅ B) :
    A ⋙ derivedTensorLeft Y ⋙ (whiskeringLeft _ _ _).obj f.totalDirectImage ≅
      B ⋙ derivedTensorLeft X ⋙ (whiskeringRight _ _ _).obj f.totalDirectImage :=
  isoWhiskerLeft A (totalDirectImageTensorLeftNatIso f) ≪≫
    (associator _ _ _).symm ≪≫ isoWhiskerRight e _

/-- The transported comparison uses the given identification inside the direct image. -/
@[reassoc]
lemma totalDirectImageTensorLeftIsoOfIso_hom_app_app {C : Type*} [Category* C]
    {A : C ⥤ FiniteLocallyFreeSheaf Y} {B : C ⥤ FiniteLocallyFreeSheaf X}
    (e : A ⋙ pullback f ≅ B) (V : C) (K : DerivedCategory X.Modules) :
    ((totalDirectImageTensorLeftIsoOfIso f e).hom.app V).app K =
      (totalDirectImageTensorLeftIso f (A.obj V)).hom.app K ≫
        f.totalDirectImage.map (((derivedTensorLeft X).map (e.hom.app V)).app K) := by
  simp only [totalDirectImageTensorLeftIsoOfIso, Iso.trans_hom, isoWhiskerLeft_hom,
    NatTrans.comp_app, whiskerLeft_app, Iso.symm_hom, associator_inv_app, isoWhiskerRight_hom,
    whiskerRight_app, Category.id_comp, Functor.comp_map, whiskeringRight_obj_map]
  rw [← Iso.app_hom, totalDirectImageTensorLeftNatIso_app]

/-- For a morphism over a common base, the total direct image commutes with
tensoring by bundles from the base. -/
def totalDirectImageTensorLeftIsoOfCompEq {p : X ⟶ S} {q : Y ⟶ S} (h : f ≫ q = p) :
    pullback q ⋙ derivedTensorLeft Y ⋙ (whiskeringLeft _ _ _).obj f.totalDirectImage ≅
      pullback p ⋙ derivedTensorLeft X ⋙ (whiskeringRight _ _ _).obj f.totalDirectImage :=
  totalDirectImageTensorLeftIsoOfIso f (pullbackCompIsoOfEq h)

/-- Over a common base the coefficient map inside the direct image is the
pullback comparison for the given triangle. -/
@[reassoc]
lemma totalDirectImageTensorLeftIsoOfCompEq_hom_app_app {p : X ⟶ S} {q : Y ⟶ S}
    (h : f ≫ q = p) (V : FiniteLocallyFreeSheaf S) (K : DerivedCategory X.Modules) :
    ((totalDirectImageTensorLeftIsoOfCompEq f h).hom.app V).app K =
      (totalDirectImageTensorLeftIso f ((pullback q).obj V)).hom.app K ≫
        f.totalDirectImage.map (((derivedTensorLeft X).map
          ((pullbackCompIsoOfEq h).hom.app V)).app K) :=
  totalDirectImageTensorLeftIsoOfIso_hom_app_app f (pullbackCompIsoOfEq h) V K

/-- A bundle from the base acts on a complex pushed forward along a section
by tensoring the original complex on the base. -/
def totalDirectImageTensorLeftSectionIso (s : SplitEpi f) :
    pullback f ⋙ derivedTensorLeft X ⋙
      (whiskeringLeft _ _ _).obj s.section_.totalDirectImage ≅
    derivedTensorLeft Y ⋙ (whiskeringRight _ _ _).obj s.section_.totalDirectImage :=
  totalDirectImageTensorLeftIsoOfIso s.section_ (pullbackCompIsoId s.id) ≪≫ leftUnitor _

/-- The comparison along a section uses the identification of the iterated
pullback with the original bundle, with no remaining unit constraint. -/
@[reassoc]
lemma totalDirectImageTensorLeftSectionIso_hom_app_app (s : SplitEpi f)
    (V : FiniteLocallyFreeSheaf Y) (K : DerivedCategory Y.Modules) :
    ((totalDirectImageTensorLeftSectionIso f s).hom.app V).app K =
      (totalDirectImageTensorLeftIso s.section_ ((pullback f).obj V)).hom.app K ≫
        s.section_.totalDirectImage.map (((derivedTensorLeft Y).map
          ((pullbackCompIsoId s.id).hom.app V)).app K) := by
  simp only [totalDirectImageTensorLeftSectionIso, Iso.trans_hom, NatTrans.comp_app,
    leftUnitor_hom_app, NatTrans.id_app]
  erw [Category.comp_id]
  exact totalDirectImageTensorLeftIsoOfIso_hom_app_app s.section_ (pullbackCompIsoId s.id) V K

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
