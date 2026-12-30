/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.Functor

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
local notation "W" X:arg => HomologicalComplex.quasiIso (Scheme.Modules X) (ComplexShape.up ℤ)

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

/-- Derived pullback by the identity is the identity functor. -/
def _root_.AlgebraicGeometry.Scheme.derivedPullbackId
    (X : Scheme.{u}) [HasDerivedCategory.{v} X.Modules] :
    derivedPullback (𝟙 X) ≅ 𝟭 _ :=
  let e : Q ⋙ 𝟭 (DerivedCategory X.Modules) ≅ P (𝟙 X) ⋙ Q :=
    rightUnitor Q ≪≫ (leftUnitor Q).symm ≪≫ isoWhiskerRight (I X).symm Q
  have := isLeftDerivedFunctor_of_inverts (W X) _ e
  leftDerivedUnique _ _ (derivedPullbackComplexCounit (𝟙 X)) e.hom (W X)

/-- The identification for the identity on a complex model. -/
@[reassoc]
theorem _root_.CochainComplex.derivedPullbackId_hom_app (K : CochainComplex X.Modules ℤ) :
    (X.derivedPullbackId).hom.app (Q.obj K) =
      (derivedPullbackComplexCounit (𝟙 X)).app K ≫ Q.map ((I X).hom.app K) := by
  have h : (X.derivedPullbackId).inv.app (Q.obj K) ≫
      (derivedPullbackComplexCounit (𝟙 X)).app K = Q.map ((I X).inv.app K) := by
    simp [Scheme.derivedPullbackId, leftDerivedUnique, leftDerivedNatIso]
  rw [← cancel_epi ((X.derivedPullbackId).inv.app (Q.obj K)), Iso.inv_hom_id_app, ← Category.assoc,
    h, ← Q.map_comp, Iso.inv_hom_id_app, map_id]
  rfl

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
