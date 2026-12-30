/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Acyclic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.ProjectionFormula
import QPainleve.AlgebraicGeometry.Modules.Pullback.FiniteLocallyFree
import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.ProjectionFormula

/-! # Derived direct image and tensoring with a vector bundle -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

open DerivedCategory CategoryTheory.MonoidalCategory

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- Tensoring a sheaf map with a pulled-back vector bundle preserves
invertibility after derived direct image for sheaves placed in any degree. -/
theorem isIso_totalDirectImage_map_pullback_whiskerLeft (V : FiniteLocallyFreeSheaf Y)
    {M N : X.Modules} (φ : M ⟶ N) {n : ℤ}
    (h : IsIso (f.totalDirectImage.map ((singleFunctor X.Modules n).map φ))) :
    IsIso (f.totalDirectImage.map ((singleFunctor X.Modules n).map
      ((Scheme.Modules.pullback f).obj V.obj ◁ φ))) := by
  rw [← FiniteLocallyFreeSheaf.pullback_obj_obj]
  let W := (FiniteLocallyFreeSheaf.pullback f).obj V
  have : PreservesLimits (tensorLeft W.obj) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isFiniteLocallyFree W.obj W.property
  let e := Functor.isoWhiskerRight
    ((tensorLeft W.obj).mapDerivedCategorySingleFunctor n) f.totalDirectImage
  exact (NatIso.isIso_map_iff e φ).mp
    (FiniteLocallyFreeSheaf.isIso_totalDirectImage_map_derivedTensoringLeft f V _ h)

/-- If the direct image of the structure sheaf is the structure sheaf via
the canonical map and higher direct images vanish, derived direct image
recovers every vector bundle from its pullback. -/
noncomputable def totalDirectImagePullbackIsoOfIsIsoApp
    (hf : ∀ U, IsIso (f.app U))
    (h : ∀ q : ℕ, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules)))
    (V : FiniteLocallyFreeSheaf Y) :
    (singleFunctor Y.Modules 0).obj V.obj ≅
      f.totalDirectImage.obj ((singleFunctor X.Modules 0).obj
        ((Scheme.Modules.pullback f).obj V.obj)) :=
  have := f.isIso_unit_app_of_isFiniteLocallyFree hf V
  (singleFunctor Y.Modules 0).mapIso (asIso ((pullbackPushforwardAdjunction f).unit.app V.obj)) ≪≫
    ((pushforward f).rightDerivedFunctorSingleIsoOfAcyclic 0 _ (fun n ↦ by
      rw [← FiniteLocallyFreeSheaf.pullback_obj_obj]
      exact FiniteLocallyFreeSheaf.isZero_higherDirectImage_pullback f V _ (h n))).symm

@[reassoc, simp]
theorem totalDirectImagePullbackIsoOfIsIsoApp_hom
    (hf : ∀ U, IsIso (f.app U))
    (h : ∀ q : ℕ, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules)))
    (V : FiniteLocallyFreeSheaf Y) :
    (f.totalDirectImagePullbackIsoOfIsIsoApp hf h V).hom =
      (singleFunctor Y.Modules 0).map ((pullbackPushforwardAdjunction f).unit.app V.obj) ≫
        ((pushforward f).rightDerivedFunctorSingleUnit 0).app
          ((Scheme.Modules.pullback f).obj V.obj) := by
  simp only [totalDirectImagePullbackIsoOfIsIsoApp, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Functor.rightDerivedFunctorSingleIsoOfAcyclic_zero_inv, asIso_hom]

/-- Pullback recovery is natural in morphisms of the underlying modules. -/
@[reassoc]
theorem totalDirectImagePullbackIsoOfIsIsoApp_naturality
    (hf : ∀ U, IsIso (f.app U))
    (h : ∀ q : ℕ, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules)))
    {V W : FiniteLocallyFreeSheaf Y} (φ : V.obj ⟶ W.obj) :
    (singleFunctor Y.Modules 0).map φ ≫ (f.totalDirectImagePullbackIsoOfIsIsoApp hf h W).hom =
      (f.totalDirectImagePullbackIsoOfIsIsoApp hf h V).hom ≫
        f.totalDirectImage.map ((singleFunctor X.Modules 0).map
          ((Scheme.Modules.pullback f).map φ)) := by
  rw [totalDirectImagePullbackIsoOfIsIsoApp_hom, totalDirectImagePullbackIsoOfIsIsoApp_hom,
    ← Functor.map_comp_assoc, ← (pullbackPushforwardAdjunction f).unit_naturality,
    Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (((pushforward f).rightDerivedFunctorSingleUnit 0).naturality
    ((Scheme.Modules.pullback f).map φ))

end AlgebraicGeometry.Scheme.Hom
