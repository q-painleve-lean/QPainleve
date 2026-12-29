/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Acyclic
public import TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.ProjectionFormula
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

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
invertibility after derived direct image. -/
theorem isIso_totalDirectImage_map_pullback_whiskerLeft (V : FiniteLocallyFreeSheaf Y)
    {M N : X.Modules} (φ : M ⟶ N)
    (h : IsIso (f.totalDirectImage.map ((singleFunctor X.Modules 0).map φ))) :
    IsIso (f.totalDirectImage.map ((singleFunctor X.Modules 0).map
      ((Scheme.Modules.pullback f).obj V.obj ◁ φ))) := by
  rw [← FiniteLocallyFreeSheaf.pullback_obj_obj]
  refine ((pushforward f).isIso_rightDerivedFunctor_map_singleFunctor_map_iff _).mpr fun n ↦ ?_
  have hn : IsIso ((f.higherDirectImage n).map φ) :=
    ((pushforward f).isIso_rightDerivedFunctor_map_singleFunctor_map_iff φ).mp h n
  exact (NatIso.isIso_map_iff (FiniteLocallyFreeSheaf.higherDirectImageTensorLeftIso f V n) φ).mp
    ((tensorLeft V.obj).map_isIso _)

/-- The canonical comparison from ordinary to derived direct image for
a sheaf with vanishing positive higher direct images. -/
noncomputable def totalDirectImageSingleIso (M : X.Modules)
    (hM : ∀ q : ℕ, IsZero ((f.higherDirectImage (q + 1)).obj M)) :
    (singleFunctor Y.Modules 0).obj ((pushforward f).obj M) ≅
      f.totalDirectImage.obj ((singleFunctor X.Modules 0).obj M) :=
  have := ((pushforward f).isIso_rightDerivedFunctorSingleUnit_app_iff M).mpr hM
  asIso (((pushforward f).rightDerivedFunctorSingleUnit 0).app M)

@[simp] theorem totalDirectImageSingleIso_hom (M : X.Modules)
    (hM : ∀ q : ℕ, IsZero ((f.higherDirectImage (q + 1)).obj M)) :
    (f.totalDirectImageSingleIso M hM).hom =
      ((pushforward f).rightDerivedFunctorSingleUnit 0).app M := by rfl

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
  (singleFunctor Y.Modules 0).mapIso (f.pushforwardPullbackIsoOfIsIsoApp hf V) ≪≫
    f.totalDirectImageSingleIso _ (fun n ↦
      FiniteLocallyFreeSheaf.isZero_higherDirectImage_pullback f V _ (h n)) ≪≫
    f.totalDirectImage.mapIso ((singleFunctor X.Modules 0).mapIso
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f V)))

@[reassoc, simp]
theorem totalDirectImagePullbackIsoOfIsIsoApp_hom
    (hf : ∀ U, IsIso (f.app U))
    (h : ∀ q : ℕ, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules)))
    (V : FiniteLocallyFreeSheaf Y) :
    (f.totalDirectImagePullbackIsoOfIsIsoApp hf h V).hom =
      (singleFunctor Y.Modules 0).map (f.pushforwardPullbackIsoOfIsIsoApp hf V).hom ≫
        ((pushforward f).rightDerivedFunctorSingleUnit 0).app
          ((FiniteLocallyFreeSheaf.pullback f).obj V).obj ≫
        f.totalDirectImage.map ((singleFunctor X.Modules 0).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f V))) := by rfl

end AlgebraicGeometry.Scheme.Hom
