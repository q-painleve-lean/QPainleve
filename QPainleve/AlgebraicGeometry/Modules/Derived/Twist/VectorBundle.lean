/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.Algebra.Homology.HomotopyCategory.KInjective
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic

/-! # Vector bundle actions and the braiding for line bundle twists -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory TauCeti.AlgebraicGeometry

universe u v

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X : Scheme.{u}}

local instance preservesLimits_tensorLeft (V : FiniteLocallyFreeSheaf X) :
    PreservesLimits (tensorLeft V.obj) :=
  SheafOfModules.preservesLimits_tensorLeft_of_isFiniteLocallyFree V.obj V.property

/-- Tensoring with a vector bundle preserves K-injective complexes, since its
left adjoint is tensoring with the dual bundle and is exact. -/
theorem isKInjective_tensorLeft (V : FiniteLocallyFreeSheaf X)
    (I : CochainComplex X.Modules ℤ) (hI : I.IsKInjective) :
    CochainComplex.IsKInjective (((tensorLeft V.obj).mapHomologicalComplex (.up ℤ)).obj I) := by
  let := exactPairingObjDual V
  have := preservesLimits_tensorLeft V.dual
  exact CochainComplex.isKInjective_map_of_adjunction (tensorLeftAdjunction V.obj V.dual.obj) I

/-- The action of finite locally free sheaves on unbounded complexes, functorial
in the coefficient bundle as well as in the complex. -/
abbrev derivedTensorLeft (X : Scheme.{u}) [HasDerivedCategory.{v} X.Modules] :
    FiniteLocallyFreeSheaf X ⥤ DerivedCategory X.Modules ⥤ DerivedCategory X.Modules where
  obj V := (tensorLeft V.obj).mapDerivedCategory
  map φ := NatTrans.mapDerivedCategory ((tensoringLeft X.Modules).map φ.hom)
  map_id V := by
    rw [ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id,
      NatTrans.mapDerivedCategory_id]
  map_comp φ ψ := by
    rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, NatTrans.mapDerivedCategory_comp]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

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

/-- On complex models, the change from right to left tensoring is induced
by the inverse braiding in every degree. -/
@[reassoc]
lemma derivedTensorRightIsoDerivedTensorLeft_hom_app_Q_obj (L : InvertibleSheaf X)
    (K : CochainComplex X.Modules ℤ) :
    (derivedTensorRightIsoDerivedTensorLeft L).hom.app (Q.obj K) =
      (tensorRight L.obj).mapDerivedCategoryFactors.hom.app K ≫
        Q.map ((NatTrans.mapHomologicalComplex
          (BraidedCategory.tensorLeftIsoTensorRight L.obj).inv (.up ℤ)).app K) ≫
        (tensorLeft L.obj).mapDerivedCategoryFactors.inv.app K := by
  simp only [derivedTensorRightIsoDerivedTensorLeft, NatIso.mapDerivedCategory_hom,
    Iso.symm_hom, NatTrans.mapDerivedCategory_app_Q_obj]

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
