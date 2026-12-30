/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.Pullback
public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Complex
import all TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage
import TauCeti.Algebra.Homology.HomotopyCategory.Functor

/-! # Total direct image along composites of scheme morphisms -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w t

namespace AlgebraicGeometry.Scheme.Hom

local notation "A" f:arg => derivedPullbackTotalDirectImageAdjunction f

variable {X Y Z : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] [HasDerivedCategory.{t} Z.Modules]
    (f : X ⟶ Y) (g : Y ⟶ Z)

local notation "G" f:arg => mapHomologicalComplex (Scheme.Modules.pushforward f) (ComplexShape.up ℤ)
local notation "R" f:arg => rightDerivedFunctorUnit (Scheme.Modules.pushforward f)
local notation "D" f:arg g:arg =>
  mapHomologicalComplexCompIso (pushforwardComp f g) (ComplexShape.up ℤ)

/-- Transport total direct image along an equality of scheme morphisms. -/
def _root_.Eq.totalDirectImageCongr {f g : X ⟶ Y} (e : f = g) :
    f.totalDirectImage ≅ g.totalDirectImage :=
  eqToIso (congrArg (fun p : X ⟶ Y ↦ p.totalDirectImage) e)

@[simp]
theorem totalDirectImageCongr_refl (f : X ⟶ Y) :
    Eq.totalDirectImageCongr (rfl : f = f) = Iso.refl _ := by
  simp [Eq.totalDirectImageCongr]

/-- On a complex, transport of total direct images agrees with termwise
transport through the canonical maps into the derived functors. -/
@[reassoc (attr := simp)]
theorem _root_.Eq.totalDirectImageCongr_hom_app_fac {f g : X ⟶ Y} (e : f = g)
    (K : CochainComplex X.Modules ℤ) :
    (R f).app K ≫ e.totalDirectImageCongr.hom.app (Q.obj K) =
      Q.map ((NatIso.mapHomologicalComplex (pushforwardCongr e) (.up ℤ)).hom.app K) ≫
        (R g).app K := by
  subst e
  simp [NatIso.mapHomologicalComplex]

/-- Composition of total direct images is the mate of pullback composition. -/
@[simp]
theorem conjugateEquiv_derivedPullbackCompIso_inv :
    conjugateEquiv (A (f ≫ g))
        ((A g).comp (A f)) (derivedPullbackCompIso f g).inv =
      (totalDirectImageCompIso f g).hom := by
  ext K
  apply (((A g).comp (A f)).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, conjugateEquiv_counit]
  erw [← derivedPullback_map_totalDirectImageCompIso_hom_app_counit f g K,
    ← (derivedPullbackCompIso f g).inv.naturality_assoc, Iso.inv_hom_id_app_assoc]
  simp [Adjunction.comp_counit_app]

/-- On complex models the comparison is induced by ordinary composition
and the two maps from termwise images into total direct images. -/
@[reassoc (attr := simp)]
theorem totalDirectImageCompIso_hom_app_Q_fac (K : CochainComplex X.Modules ℤ) :
    (R (f ≫ g)).app K ≫ (totalDirectImageCompIso f g).hom.app (Q.obj K) =
      Q.map ((D f g).inv.app K) ≫ (R g).app ((G f).obj K) ≫
        g.totalDirectImage.map ((R f).app K) := by
  simp only [rightDerivedFunctorUnit_app, mapHomologicalComplexCompQIso_hom_app,
    mapHomotopyCategoryFactors_inv_app, map_id, Category.assoc, map_comp]
  erw [(totalDirectImageCompIso f g).hom.naturality ((quotientCompQhIso X.Modules).hom.app K)]
  have h := totalDirectImageCompIso_hom_app_fac f g
    ((HomotopyCategory.quotient _ _).obj K)
  rw [mapHomotopyCategoryCompIso_inv_app_quotient_obj] at h
  erw [reassoc_of% h, quotientCompQhIso_inv_naturality_assoc]
  simp only [Functor.comp_map, ← map_comp_assoc]
  erw [Iso.hom_inv_id_app_assoc, Category.id_comp, Category.id_comp, Category.id_comp]
  rfl

local notation "J" X:arg => NatIso.mapHomologicalComplex (pushforwardId X) (ComplexShape.up ℤ) ≪≫
  mapHomologicalComplexIdIso (Scheme.Modules X) (ComplexShape.up ℤ)

/-- The identification for the identity recovers ordinary identity pushforward
after the map from the termwise image. -/
@[reassoc (attr := simp)]
theorem _root_.CochainComplex.totalDirectImageIdIso_hom_app_fac
    (K : CochainComplex X.Modules ℤ) :
    (R (𝟙 X)).app K ≫ (totalDirectImageIdIso X).hom.app (Q.obj K) =
      Q.map ((J X).hom.app K) := by
  simp [totalDirectImageIdIso]

/-- The canonical identity comparisons for pullback and direct image are mates. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.conjugateEquiv_derivedPullbackIdIso_hom
    (X : Scheme.{u}) [HasDerivedCategory.{v} X.Modules] :
    conjugateEquiv Adjunction.id (A (𝟙 X)) (derivedPullbackIdIso X).hom =
      (totalDirectImageIdIso X).inv := by
  have h : (derivedPullbackIdIso X).hom =
      ((A (𝟙 X)).leftAdjointIdIso (totalDirectImageIdIso X)).hom := by
    ext K
    rw [derivedPullbackIdIso_hom_app, Adjunction.leftAdjointIdIso_hom_app]
  rw [h, Adjunction.conjugateEquiv_leftAdjointIdIso_hom]

end AlgebraicGeometry.Scheme.Hom
