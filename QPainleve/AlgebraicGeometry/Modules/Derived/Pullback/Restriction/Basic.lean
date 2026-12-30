/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
public import QPainleve.AlgebraicGeometry.Modules.Pullback.CommSq
public import TauCeti.AlgebraicGeometry.Modules.Derived.KFlat

/-! # Derived pullback on a commutative square of opens -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w v' w'

namespace CategoryTheory.CommSq

variable {X Y S T : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] [HasDerivedCategory.{v'} S.Modules]
    [HasDerivedCategory.{w'} T.Modules]
    {j : S ⟶ X} {g : S ⟶ T} {f : X ⟶ Y} {i : T ⟶ Y}
    [IsOpenImmersion i] [IsOpenImmersion j]

local notation "W" => HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)

private def restrictComparison (h : CommSq j g f i) :
    Q ⋙ (i.derivedRestrict ⋙ g.derivedPullback) ⟶
      ((pullback f).mapHomologicalComplex (.up ℤ) ⋙ Q) ⋙ j.derivedRestrict := by
  let e := restrictCompPullbackIso h
  let P := (pullback f).mapHomologicalComplex (.up ℤ)
  let A := (Scheme.Modules.restrictFunctor i).mapHomologicalComplex (.up ℤ)
  let q : A ⋙ (pullback g).mapHomologicalComplex (.up ℤ) ≅
      P ⋙ (Scheme.Modules.restrictFunctor j).mapHomologicalComplex (.up ℤ) :=
    NatIso.mapHomologicalComplex e (.up ℤ)
  exact
    (associator _ _ _).inv ≫
      whiskerRight (Scheme.Modules.restrictFunctor i).mapDerivedCategoryFactors.hom _ ≫
      (associator _ _ _).hom ≫ whiskerLeft A g.derivedPullbackComplexCounit ≫
      (associator _ _ _).inv ≫
      whiskerRight q.hom Q ≫
      (associator _ _ _).hom ≫
      whiskerLeft P (Scheme.Modules.restrictFunctor j).mapDerivedCategoryFactors.inv ≫
      (associator _ _ _).inv

private instance (h : CommSq j g f i) :
    (i.derivedRestrict ⋙ g.derivedPullback).IsLeftDerivedFunctor (restrictComparison h) W := by
  apply (f.derives_pullback.comp j.derivedRestrict).isLeftDerivedFunctor_of_isIso
  intro K
  erw [CochainComplex.KFlat.localizerMorphism_functor, ObjectProperty.ι_obj]
  simp only [restrictComparison, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
  infer_instance

/-- Derived pullback commutes with restriction on a commutative square of opens.
Restriction preserves K-flat complexes, so the comparison requires neither flatness
of the horizontal maps nor a cartesian square. -/
def derivedPullbackCompDerivedRestrictIso (h : CommSq j g f i) :
    f.derivedPullback ⋙ j.derivedRestrict ≅ i.derivedRestrict ⋙ g.derivedPullback := by
  have := f.derives_pullback.isLeftDerivedFunctor_comp f.derivedPullbackComplexCounit
    j.derivedRestrict
  exact leftDerivedUnique _ _
    ((associator _ _ _).inv ≫ whiskerRight f.derivedPullbackComplexCounit
    j.derivedRestrict)
    (restrictComparison h) W

/-- On a complex the comparison intertwines the derived counits with the ordinary
restriction and pullback isomorphism. -/
@[reassoc]
lemma derivedPullbackCompDerivedRestrictIso_hom_app_fac (h : CommSq j g f i)
    (K : CochainComplex Y.Modules ℤ) :
    (derivedPullbackCompDerivedRestrictIso h).hom.app (Q.obj K) ≫
      g.derivedPullback.map
        ((Scheme.Modules.restrictFunctor i).mapDerivedCategoryFactors.hom.app K) ≫
      g.derivedPullbackComplexCounit.app
        (((Scheme.Modules.restrictFunctor i).mapHomologicalComplex (.up ℤ)).obj K) ≫
      Q.map ((NatIso.mapHomologicalComplex (restrictCompPullbackIso h) (.up ℤ)).hom.app K) ≫
      (Scheme.Modules.restrictFunctor j).mapDerivedCategoryFactors.inv.app
        (((pullback f).mapHomologicalComplex (.up ℤ)).obj K) =
      j.derivedRestrict.map (f.derivedPullbackComplexCounit.app K) := by
  have := f.derives_pullback.isLeftDerivedFunctor_comp f.derivedPullbackComplexCounit
    j.derivedRestrict
  have he := leftDerivedNatTrans_app (f.derivedPullback ⋙ j.derivedRestrict)
    (i.derivedRestrict ⋙ g.derivedPullback)
    ((associator _ _ _).inv ≫ whiskerRight f.derivedPullbackComplexCounit
    j.derivedRestrict)
    (restrictComparison h) W (𝟙 _) K
  simpa only [derivedPullbackCompDerivedRestrictIso, leftDerivedUnique, leftDerivedNatIso,
    restrictComparison, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    associator_inv_app, associator_hom_app, NatTrans.id_app, Category.id_comp,
    Category.comp_id, Iso.refl_hom] using he

variable (h : CommSq j g f i) (K : CochainComplex Y.Modules ℤ)

@[reassoc, simp]
lemma derivedPullbackCompDerivedRestrictIso_hom_app
    [IsIso (g.derivedPullbackComplexCounit.app
      (((Scheme.Modules.restrictFunctor i).mapHomologicalComplex (.up ℤ)).obj K))] :
    (derivedPullbackCompDerivedRestrictIso h).hom.app (Q.obj K) =
      j.derivedRestrict.map (f.derivedPullbackComplexCounit.app K) ≫
      (Scheme.Modules.restrictFunctor j).mapDerivedCategoryFactors.hom.app
        (((pullback f).mapHomologicalComplex (.up ℤ)).obj K) ≫
      Q.map ((NatIso.mapHomologicalComplex (restrictCompPullbackIso h) (.up ℤ)).inv.app K) ≫
      inv (g.derivedPullbackComplexCounit.app
        (((Scheme.Modules.restrictFunctor i).mapHomologicalComplex (.up ℤ)).obj K)) ≫
      g.derivedPullback.map
        ((Scheme.Modules.restrictFunctor i).mapDerivedCategoryFactors.inv.app K) := by
  rw [← derivedPullbackCompDerivedRestrictIso_hom_app_fac h K]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Q.map_comp_assoc,
    Iso.hom_inv_id_app]
  erw [Q.map_id, Category.id_comp, IsIso.hom_inv_id_assoc, ← Functor.map_comp,
    Iso.hom_inv_id_app, Functor.map_id, Category.comp_id]

@[reassoc, simp]
lemma derivedPullbackCompDerivedRestrictIso_inv_app
    [IsIso (f.derivedPullbackComplexCounit.app K)] :
    (derivedPullbackCompDerivedRestrictIso h).inv.app (Q.obj K) =
      g.derivedPullback.map
        ((Scheme.Modules.restrictFunctor i).mapDerivedCategoryFactors.hom.app K) ≫
      g.derivedPullbackComplexCounit.app
        (((Scheme.Modules.restrictFunctor i).mapHomologicalComplex (.up ℤ)).obj K) ≫
      Q.map ((NatIso.mapHomologicalComplex (restrictCompPullbackIso h) (.up ℤ)).hom.app K) ≫
      (Scheme.Modules.restrictFunctor j).mapDerivedCategoryFactors.inv.app
        (((pullback f).mapHomologicalComplex (.up ℤ)).obj K) ≫
      j.derivedRestrict.map (inv (f.derivedPullbackComplexCounit.app K)) := by
  rw [← cancel_epi ((derivedPullbackCompDerivedRestrictIso h).hom.app (Q.obj K)),
    Iso.hom_inv_id_app, derivedPullbackCompDerivedRestrictIso_hom_app_fac_assoc,
    ← Functor.map_comp, IsIso.hom_inv_id, Functor.map_id]
  rfl

end CategoryTheory.CommSq
