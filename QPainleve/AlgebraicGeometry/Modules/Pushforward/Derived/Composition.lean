/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Adjunction
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Composition

/-! # Total direct image along composites of scheme morphisms -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w t

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] [HasDerivedCategory.{t} Z.Modules]
    (f : X ⟶ Y) (g : Y ⟶ Z)

local notation "G" f:arg => mapHomologicalComplex (Scheme.Modules.pushforward f) (ComplexShape.up ℤ)
local notation "R" f:arg => rightDerivedFunctorUnit (Scheme.Modules.pushforward f)
local notation "D" f:arg g:arg =>
  mapHomologicalComplexCompIso (pushforwardComp f g) (ComplexShape.up ℤ)
local notation "A" f:arg => pullbackPushforwardAdjunction f

/-- The comparison from the total direct image along a composite to the iterated
total direct image, obtained by adjunction from composition of derived pullbacks. -/
def totalDirectImageCompIso :
    (f ≫ g).totalDirectImage ≅ f.totalDirectImage ⋙ g.totalDirectImage :=
  conjugateIsoEquiv (f ≫ g).derivedPullbackAdj
    (g.derivedPullbackAdj.comp f.derivedPullbackAdj) (derivedPullbackComp f g)

/-- Composition of total direct images is the mate of pullback composition. -/
@[simp]
theorem conjugateEquiv_derivedPullbackComp_hom :
    conjugateEquiv (f ≫ g).derivedPullbackAdj
        (g.derivedPullbackAdj.comp f.derivedPullbackAdj) (derivedPullbackComp f g).hom =
      (totalDirectImageCompIso f g).hom := by
  simp [totalDirectImageCompIso]

/-- On complex models the comparison is induced by ordinary composition
and the two maps from termwise images into total direct images. -/
@[reassoc]
theorem totalDirectImageCompIso_hom_app_fac (K : CochainComplex X.Modules ℤ) :
    (R (f ≫ g)).app K ≫ (totalDirectImageCompIso f g).hom.app (Q.obj K) =
      Q.map ((D f g).inv.app K) ≫ (R g).app ((G f).obj K) ≫
        g.totalDirectImage.map ((R f).app K) := by
  apply ((g.derivedPullbackAdj.comp f.derivedPullbackAdj).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, map_comp, Category.assoc]
  erw [← conjugateEquiv_derivedPullbackComp_hom, conjugateEquiv_counit,
    (derivedPullbackComp f g).hom.naturality_assoc, map_comp_derivedPullbackAdj_counit_app,
    derivedPullbackComp_hom_app_comp_assoc]
  simp only [Functor.comp_map, Adjunction.comp_counit_app]
  have h := g.derivedPullbackAdj.counit.naturality ((R f).app K)
  simp only [Functor.comp_map, Functor.id_map] at h
  erw [← f.derivedPullback.map_comp_assoc, ← f.derivedPullback.map_comp_assoc,
    ← f.derivedPullback.map_comp_assoc, Category.assoc, Category.assoc, h,
    map_comp_derivedPullbackAdj_counit_app_assoc]
  erw [g.derivedPullbackCounit.naturality_assoc ((D f g).inv.app K)]
  simp only [map_comp, Category.assoc, Functor.comp_map, map_comp_derivedPullbackAdj_counit_app]
  erw [f.derivedPullbackCounit.naturality_assoc, f.derivedPullbackCounit.naturality_assoc]
  simp only [Functor.comp_map, ← Q.map_comp]
  congr 3
  ext n : 1
  have hc := conjugateEquiv_counit (A (f ≫ g)) ((A g).comp (A f))
    (pullbackComp f g).hom (K.X n)
  have he : conjugateEquiv (A (f ≫ g)) ((A g).comp (A f)) (pullbackComp f g).hom =
      (pushforwardComp f g).inv := by simp [pullbackComp, Adjunction.leftAdjointCompIso]
  rw [he] at hc
  simpa only [HomologicalComplex.comp_f, mapHomologicalComplexCompIso_hom_app_f,
    Adjunction.mapHomologicalComplex_counit_app_f, Functor.mapHomologicalComplex_map_f,
    mapHomologicalComplexCompIso_inv_app_f, Adjunction.comp_counit_app, Functor.comp_map]
    using! hc.symm

end AlgebraicGeometry.Scheme.Hom
