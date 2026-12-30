/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.ProjectionFormula
public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

/-! # The projection formula for right twists by line bundles -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Modules
variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]

/-- Braiding identifies the right line bundle twist with the left action of the
associated vector bundle. -/
def derivedTensorRightIsoDerivedTensorLeft (L : InvertibleSheaf X) :
    derivedTensorRight L ≅
      (FiniteLocallyFreeSheaf.derivedTensorLeft X).obj
        ((InvertibleSheaf.toFiniteLocallyFree X).obj L) :=
  have : PreservesLimits (tensorLeft L.obj) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree L.obj
  (NatIso.mapDerivedCategory (BraidedCategory.tensorLeftIsoTensorRight L.obj).symm :
    (tensorRight L.obj).mapDerivedCategory ≅ (tensorLeft L.obj).mapDerivedCategory)

/-- Braiding commutes with a change of line bundle. -/
lemma derivedTensorRightIsoDerivedTensorLeft_naturality
    {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    derivedTensorRightMap φ ≫ (derivedTensorRightIsoDerivedTensorLeft M).hom =
      (derivedTensorRightIsoDerivedTensorLeft L).hom ≫
        (FiniteLocallyFreeSheaf.derivedTensorLeft X).map
          ((InvertibleSheaf.toFiniteLocallyFree X).map φ) := by
  have : PreservesLimits (tensorLeft L.obj) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree L.obj
  have : PreservesLimits (tensorLeft M.obj) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree M.obj
  have h : (tensoringRight X.Modules).map φ.hom ≫
      (BraidedCategory.tensorLeftIsoTensorRight M.obj).inv =
      (BraidedCategory.tensorLeftIsoTensorRight L.obj).inv ≫
        (tensoringLeft X.Modules).map φ.hom := by
    apply NatTrans.ext
    funext N
    exact BraidedCategory.braiding_inv_naturality_right N φ.hom
  have e := congrArg (fun τ : tensorRight L.obj ⟶ tensorLeft M.obj ↦
    NatTrans.mapDerivedCategory τ) h
  simp only [NatTrans.mapDerivedCategory_comp] at e
  simp only [derivedTensorRightIsoDerivedTensorLeft, NatIso.mapDerivedCategory_hom]
  exact e

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    (f : X ⟶ Y) (L : InvertibleSheaf Y)

/-- The total direct image commutes with the right twist by a line bundle
from the target. -/
def totalDirectImageDerivedTensorRightIso :
    f.totalDirectImage ⋙ derivedTensorRight L ≅
      derivedTensorRight ((InvertibleSheaf.pullback f).obj L) ⋙ f.totalDirectImage :=
  Functor.isoWhiskerLeft _ (derivedTensorRightIsoDerivedTensorLeft L) ≪≫
    FiniteLocallyFreeSheaf.totalDirectImageTensorLeftIso f _ ≪≫
      Functor.isoWhiskerRight
        ((FiniteLocallyFreeSheaf.derivedTensorLeft X).mapIso
          (InvertibleSheaf.pullbackToFiniteLocallyFreeIso f L) ≪≫
            (derivedTensorRightIsoDerivedTensorLeft _).symm) _

/-- Twisting by a line bundle from the target preserves and reflects morphisms
inverted by the total direct image. -/
theorem isIso_totalDirectImage_map_derivedTensorRight_iff
    {K M : DerivedCategory X.Modules} (φ : K ⟶ M) :
    IsIso (f.totalDirectImage.map ((derivedTensorRight
      ((InvertibleSheaf.pullback f).obj L)).map φ)) ↔ IsIso (f.totalDirectImage.map φ) := by
  refine (NatIso.isIso_map_iff (f.totalDirectImageDerivedTensorRightIso L) φ).symm.trans ?_
  exact isIso_iff_of_reflects_iso _ (derivedTensorRight L)

/-- A pulled-back line bundle twist preserves and reflects vanishing of the
total direct image. -/
theorem isZero_totalDirectImage_derivedTensorRight_iff (K : DerivedCategory X.Modules) :
    IsZero (f.totalDirectImage.obj ((derivedTensorRight
      ((InvertibleSheaf.pullback f).obj L)).obj K)) ↔ IsZero (f.totalDirectImage.obj K) := by
  exact ((f.totalDirectImageDerivedTensorRightIso L).app K).isZero_iff.symm.trans
    ((derivedTensorRight L).isZero_obj_iff_of_isEquivalence _)

/-- The projection formula for right twists respects arbitrary line bundle maps. -/
@[reassoc]
theorem totalDirectImageDerivedTensorRightIso_hom_naturality_left
    {L M : InvertibleSheaf Y} (φ : L ⟶ M) (K : DerivedCategory X.Modules) :
    (derivedTensorRightMap φ).app (f.totalDirectImage.obj K) ≫
        (f.totalDirectImageDerivedTensorRightIso M).hom.app K =
      (f.totalDirectImageDerivedTensorRightIso L).hom.app K ≫
        f.totalDirectImage.map
          ((derivedTensorRightMap ((InvertibleSheaf.pullback f).map φ)).app K) := by
  let A := FiniteLocallyFreeSheaf.derivedTensorLeft X
  have hb := NatTrans.congr_app (derivedTensorRightIsoDerivedTensorLeft_naturality φ)
    (f.totalDirectImage.obj K)
  have he := NatTrans.congr_app
    (FiniteLocallyFreeSheaf.totalDirectImageTensorLeftIso_hom_naturality_left f
      ((InvertibleSheaf.toFiniteLocallyFree Y).map φ)) K
  have hc' := congrArg A.map (InvertibleSheaf.pullbackToFiniteLocallyFreeIso_naturality f φ)
  rw [A.map_comp, A.map_comp] at hc'
  have hc := NatTrans.congr_app hc' K
  have hd := NatTrans.congr_app
    (derivedTensorRightIsoDerivedTensorLeft_naturality ((InvertibleSheaf.pullback f).map φ)) K
  simp only [A, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app] at hb he hc hd
  simp only [totalDirectImageDerivedTensorRightIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc, hb, Category.assoc, reassoc_of% he,
    ← Functor.map_comp, ← Functor.map_comp, reassoc_of% hc, Category.assoc]
  congr 4
  rw [← cancel_mono
    ((derivedTensorRightIsoDerivedTensorLeft ((InvertibleSheaf.pullback f).obj M)).hom.app K),
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.assoc, hd,
    Iso.inv_hom_id_app_assoc]

end AlgebraicGeometry.Scheme.Hom
