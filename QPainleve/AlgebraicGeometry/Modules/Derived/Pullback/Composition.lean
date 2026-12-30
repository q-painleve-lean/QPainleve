/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Adjunction
import TauCeti.Algebra.Homology.HomotopyCategory.Functor
import QPainleve.AlgebraicGeometry.Modules.Pullback.Identity
import all TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage

/-! # Composition of derived pullbacks -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w t

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] [HasDerivedCategory.{t} Z.Modules]

local notation "P" f:arg => mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ)
local notation "C" f:arg g:arg =>
  mapHomologicalComplexCompIso (pullbackComp f g) (ComplexShape.up ℤ)

variable (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The composition comparison intertwines the maps to termwise pullbacks. -/
@[reassoc (attr := simp)]
theorem derivedPullbackCompIso_inv_app_comp (K : CochainComplex Z.Modules ℤ) :
    (derivedPullbackCompIso f g).inv.app (Q.obj K) ≫ (f ≫ g).derivedPullbackComplexCounit.app K =
      f.derivedPullback.map (g.derivedPullbackComplexCounit.app K) ≫
        f.derivedPullbackComplexCounit.app ((P g).obj K) ≫ Q.map ((C f g).hom.app K) := by
    rw [← cancel_epi ((derivedPullbackCompIso f g).hom.app (Q.obj K))]
    simp only [Iso.hom_inv_id_app_assoc,
      derivedPullbackComplexCounit_app, map_comp, Category.assoc]
    erw [← (derivedPullbackCompIso f g).hom.naturality_assoc]
    simp only [← map_comp_assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]
    have h := derivedPullbackCompIso_hom_app_fac f g
      ((HomotopyCategory.quotient _ _).obj K)
    rw [mapHomotopyCategoryCompIso_hom_app_quotient_obj] at h
    erw [← quotientCompQhIso_hom_naturality, reassoc_of% h]

local notation "I" X:arg => NatIso.mapHomologicalComplex (pullbackId X) (ComplexShape.up ℤ) ≪≫
  mapHomologicalComplexIdIso (Scheme.Modules X) (ComplexShape.up ℤ)

local notation "G" f:arg => mapHomologicalComplex (Scheme.Modules.pushforward f) (ComplexShape.up ℤ)
local notation "R" f:arg => rightDerivedFunctorUnit (Scheme.Modules.pushforward f)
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

/-- The identification for the identity on a complex model. -/
@[reassoc]
theorem _root_.CochainComplex.derivedPullbackIdIso_hom_app (K : CochainComplex X.Modules ℤ) :
    (derivedPullbackIdIso X).hom.app (Q.obj K) =
      (derivedPullbackComplexCounit (𝟙 X)).app K ≫ Q.map ((I X).hom.app K) := by
  have hJ : Q.map ((J X).hom.app K) ≫ (totalDirectImageIdIso X).inv.app (Q.obj K) =
      (R (𝟙 X)).app K := by
    erw [← CochainComplex.totalDirectImageIdIso_hom_app_fac, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id]
  rw [← cancel_epi ((derivedPullback (𝟙 X)).map (Q.map ((J X).hom.app K))),
    Scheme.Hom.derivedPullbackIdIso_hom_app, ← map_comp_assoc, hJ,
    map_comp_derivedPullbackAdj_counit_app]
  erw [(derivedPullbackComplexCounit (𝟙 X)).naturality_assoc, ← Q.map_comp,
    (I X).hom.naturality, Functor.id_map]
  suffices (I X).hom.app ((G (𝟙 X)).obj K) ≫ (J X).hom.app K =
      ((pullbackPushforwardAdjunction (𝟙 X)).mapHomologicalComplex (.up ℤ)).counit.app K by
    rw [← this]
    rfl
  ext n : 1
  simpa only [Iso.trans_hom, NatTrans.comp_app, HomologicalComplex.comp_f,
    NatIso.mapHomologicalComplex_hom_app_f, mapHomologicalComplexIdIso_hom_app_f,
    Category.comp_id, Adjunction.mapHomologicalComplex_counit_app_f] using!
    pullbackId_comp_pushforwardId (K.X n)

/-- Transport derived pullback along an equality of scheme morphisms. -/
def _root_.Eq.derivedPullbackCongr
    {f g : X ⟶ Y} (e : f = g) : f.derivedPullback ≅ g.derivedPullback :=
  eqToIso (congrArg (fun p : X ⟶ Y ↦ p.derivedPullback) e)

@[simp]
theorem derivedPullbackCongr_refl (f : X ⟶ Y) :
    Eq.derivedPullbackCongr (rfl : f = f) = Iso.refl _ := by
  simp [Eq.derivedPullbackCongr]

/-- Comparison with termwise transport on a complex model. -/
@[reassoc (attr := simp)]
theorem _root_.Eq.derivedPullbackCongr_hom_app_comp {f g : X ⟶ Y} (e : f = g)
    (K : CochainComplex Y.Modules ℤ) :
    e.derivedPullbackCongr.hom.app (Q.obj K) ≫ g.derivedPullbackComplexCounit.app K =
      f.derivedPullbackComplexCounit.app K ≫
        Q.map ((NatIso.mapHomologicalComplex (pullbackCongr e) (.up ℤ)).hom.app K) := by
  subst e
  have h : (NatIso.mapHomologicalComplex (pullbackCongr (rfl : f = f)) (.up ℤ)).hom.app K =
      𝟙 _ := by ext; simp [pullbackCongr]
  rw [h]
  simp [Eq.derivedPullbackCongr]

end AlgebraicGeometry.Scheme.Hom
