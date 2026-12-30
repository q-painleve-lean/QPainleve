/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Square
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
public import TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-! # The unbounded projection formula for vector bundles -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory TauCeti.AlgebraicGeometry

universe u v w

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X Y : Scheme.{u}}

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

variable (f : X ⟶ Y)

/-- The ordinary projection isomorphism respects maps of coefficient bundles. -/
@[reassoc]
lemma pushforwardTensorLeftIso_hom_naturality_left
    {V W : FiniteLocallyFreeSheaf Y} (φ : V ⟶ W) (N : X.Modules) :
    φ.hom ▷ (pushforward f).obj N ≫ (pushforwardTensorLeftIso f W).hom.app N =
      (pushforwardTensorLeftIso f V).hom.app N ≫
        (pushforward f).map (((pullback f).map φ).hom ▷ N) := by
  rw [pushforwardTensorLeftIso_hom_app, pushforwardTensorLeftIso_hom_app,
    f.tensorPushforwardHom_naturality_left_assoc, pullback_map_hom]
  simp only [comp_whiskerRight, Functor.map_comp, Category.assoc]
  simp [eqToHom_map]

variable [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- The projection formula for an arbitrary scheme morphism, a finite locally
free sheaf on the target and an unbounded complex on the source. -/
def totalDirectImageTensorLeftIso (V : FiniteLocallyFreeSheaf Y) :
    f.totalDirectImage ⋙ (derivedTensorLeft Y).obj V ≅
      (derivedTensorLeft X).obj ((pullback f).obj V) ⋙ f.totalDirectImage :=
  NatIso.rightDerivedFunctorCompMapDerivedCategoryIso (pushforwardTensorLeftIso f V)
    (isKInjective_tensorLeft _)

/-- Computing the projection formula on a complex recovers the termwise
projection maps after precomposition with the canonical comparison into the
total direct image. No acyclicity hypothesis is required. -/
@[reassoc]
lemma totalDirectImageTensorLeftIso_hom_app_quotient
    (V : FiniteLocallyFreeSheaf Y) (K : CochainComplex X.Modules ℤ) :
    ((derivedTensorLeft Y).obj V).map
        ((pushforward f).rightDerivedFunctorUnith.app ((HomotopyCategory.quotient _ _).obj K)) ≫
      (totalDirectImageTensorLeftIso f V).hom.app
        (Qh.obj ((HomotopyCategory.quotient _ _).obj K)) =
      (tensorLeft V.obj).mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient _ _).obj
        (((pushforward f).mapHomologicalComplex (.up ℤ)).obj K)) ≫
      Qh.map ((HomotopyCategory.quotient _ _).map
        ((NatTrans.mapHomologicalComplex (pushforwardTensorLeftIso f V).hom _).app K)) ≫
      (pushforward f).rightDerivedFunctorUnith.app ((HomotopyCategory.quotient _ _).obj
        (((tensorLeft ((pullback f).obj V).obj).mapHomologicalComplex (.up ℤ)).obj K)) ≫
      f.totalDirectImage.map
        ((tensorLeft ((pullback f).obj V).obj).mapDerivedCategoryFactorsh.inv.app
          ((HomotopyCategory.quotient _ _).obj K)) :=
  NatIso.rightDerivedFunctorCompMapDerivedCategoryIso_hom_app_quotient
    (pushforwardTensorLeftIso f V) (isKInjective_tensorLeft _) K

/-- The unbounded projection formula is natural in morphisms of vector bundles. -/
theorem totalDirectImageTensorLeftIso_hom_naturality_left
    {V W : FiniteLocallyFreeSheaf Y} (φ : V ⟶ W) :
    Functor.whiskerLeft f.totalDirectImage ((derivedTensorLeft Y).map φ) ≫
        (totalDirectImageTensorLeftIso f W).hom =
      (totalDirectImageTensorLeftIso f V).hom ≫ Functor.whiskerRight
        ((derivedTensorLeft X).map ((pullback f).map φ)) f.totalDirectImage :=
  NatIso.rightDerivedFunctorCompMapDerivedCategoryIso_naturality
    (pushforwardTensorLeftIso f V) (isKInjective_tensorLeft _)
    (pushforwardTensorLeftIso f W) (isKInjective_tensorLeft _)
    ((tensoringLeft X.Modules).map ((pullback f).map φ).hom)
    ((tensoringLeft Y.Modules).map φ.hom)
    (pushforwardTensorLeftIso_hom_naturality_left f φ)

/-- The projection formula as an isomorphism of bifunctors in the vector bundle
and the complex. -/
def totalDirectImageTensorLeftNatIso :
    derivedTensorLeft Y ⋙ (Functor.whiskeringLeft _ _ _).obj f.totalDirectImage ≅
      pullback f ⋙ derivedTensorLeft X ⋙
        (Functor.whiskeringRight _ _ _).obj f.totalDirectImage :=
  NatIso.ofComponents (totalDirectImageTensorLeftIso f)
    (fun φ ↦ totalDirectImageTensorLeftIso_hom_naturality_left f φ)

/-- Evaluation at a bundle gives the projection formula for that bundle. -/
@[simp]
lemma totalDirectImageTensorLeftNatIso_app (V : FiniteLocallyFreeSheaf Y) :
    (totalDirectImageTensorLeftNatIso f).app V = totalDirectImageTensorLeftIso f V := by
  ext
  rfl

/-- Tensoring by a pulled-back vector bundle preserves morphisms inverted by
the total direct image. -/
theorem isIso_totalDirectImage_map_derivedTensorLeft (V : FiniteLocallyFreeSheaf Y)
    {K L : DerivedCategory X.Modules} (φ : K ⟶ L) (h : IsIso (f.totalDirectImage.map φ)) :
    IsIso (f.totalDirectImage.map (((derivedTensorLeft X).obj ((pullback f).obj V)).map φ)) :=
  (NatIso.isIso_map_iff (totalDirectImageTensorLeftIso f V) φ).mp
    (((derivedTensorLeft Y).obj V).map_isIso _)

/-- The kernel of the total direct image is stable under tensoring by pullbacks
of vector bundles. -/
theorem isZero_totalDirectImage_derivedTensorLeft (V : FiniteLocallyFreeSheaf Y)
    {K : DerivedCategory X.Modules} (h : IsZero (f.totalDirectImage.obj K)) :
    IsZero (f.totalDirectImage.obj (((derivedTensorLeft X).obj ((pullback f).obj V)).obj K)) :=
  IsZero.of_iso (((derivedTensorLeft Y).obj V).map_isZero h)
    ((totalDirectImageTensorLeftIso f V).symm.app K)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
