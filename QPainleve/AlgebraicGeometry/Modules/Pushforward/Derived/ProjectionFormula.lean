/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Square
public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Complex
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.ProjectionFormula
public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.VectorBundle
public import TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage

/-! # The unbounded projection formula for vector bundles -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory TauCeti.AlgebraicGeometry

universe u v w

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X Y : Scheme.{u}}

attribute [local instance] preservesLimits_tensorLeft

variable (f : X ⟶ Y)
variable [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- The projection formula for an arbitrary scheme morphism, a finite locally
free sheaf on the target and an unbounded complex on the source. -/
def totalDirectImageTensorLeftIso (V : FiniteLocallyFreeSheaf Y) :
    f.totalDirectImage ⋙ (derivedTensorLeft Y).obj V ≅
      (derivedTensorLeft X).obj ((pullback f).obj V) ⋙ f.totalDirectImage :=
  NatIso.rightDerivedFunctorCompMapDerivedCategoryIso (pushforwardTensorLeftIso f V)
    (isKInjective_tensorLeft _)

/-- On any complex model, applying the ordinary projection formula in every
degree agrees with the derived comparison after the canonical maps from
termwise direct images. No K-injectivity hypothesis is needed. -/
@[reassoc]
lemma totalDirectImageTensorLeftIso_hom_app_Q_obj (V : FiniteLocallyFreeSheaf Y)
    (K : CochainComplex X.Modules ℤ) :
    ((derivedTensorLeft Y).obj V).map ((pushforward f).rightDerivedFunctorUnit.app K) ≫
        (totalDirectImageTensorLeftIso f V).hom.app (Q.obj K) ≫
        f.totalDirectImage.map
          ((tensorLeft ((pullback f).obj V).obj).mapDerivedCategoryFactors.hom.app K) =
      (tensorLeft V.obj).mapDerivedCategoryFactors.hom.app
        (((pushforward f).mapHomologicalComplex (.up ℤ)).obj K) ≫
        Q.map ((NatTrans.mapHomologicalComplex (pushforwardTensorLeftIso f V).hom _).app K) ≫
        (pushforward f).rightDerivedFunctorUnit.app
          (((tensorLeft ((pullback f).obj V).obj).mapHomologicalComplex (.up ℤ)).obj K) := by
  let S := tensorLeft ((pullback f).obj V).obj
  let e := totalDirectImageTensorLeftIso f V
  have hn := e.hom.naturality ((quotientCompQhIso X.Modules).hom.app K)
  simp only [Functor.comp_map] at hn
  rw [Functor.rightDerivedFunctorUnit_app, Functor.rightDerivedFunctorUnit_app,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% hn]
  erw [NatIso.rightDerivedFunctorCompMapDerivedCategoryIso_hom_app_quotient_assoc
    (pushforwardTensorLeftIso f V) (isKInjective_tensorLeft _) K]
  have hs : S.mapDerivedCategoryFactorsh.inv.app ((HomotopyCategory.quotient _ _).obj K) ≫
      S.mapDerivedCategory.map ((quotientCompQhIso X.Modules).hom.app K) ≫
        S.mapDerivedCategoryFactors.hom.app K =
      (quotientCompQhIso X.Modules).hom.app ((S.mapHomologicalComplex (.up ℤ)).obj K) := by
    rw [← cancel_epi (S.mapDerivedCategoryFactorsh.hom.app _), Iso.hom_inv_id_app_assoc]
    simp [Functor.mapDerivedCategoryFactorsh_hom_app, Functor.mapHomotopyCategoryFactors_inv_app]
  erw [← f.totalDirectImage.map_comp, ← f.totalDirectImage.map_comp, hs]
  simp only [Functor.mapHomologicalComplexCompQIso_hom_app,
    Functor.mapDerivedCategoryFactorsh_hom_app, Functor.mapHomotopyCategoryFactors_inv_app,
    Category.assoc]
  erw [Qh.map_id, Qh.map_id, Qh.map_id, Category.comp_id, Category.id_comp, Category.id_comp,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    quotientCompQhIso_inv_naturality_assoc]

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
