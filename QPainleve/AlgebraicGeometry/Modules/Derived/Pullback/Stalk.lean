/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Basic
public import QPainleve.AlgebraicGeometry.Modules.Pullback.Stalk
public import QPainleve.AlgebraicGeometry.Modules.Stalk.KFlat
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange

/-! # Stalks of unbounded derived pullbacks -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti

universe u v w v' w'

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    (f : X ⟶ Y) (x : X) [HasDerivedCategory.{v'} (ModuleCat.{u} (X.presheaf.stalk x))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (Y.presheaf.stalk (f x)))]

local notation "S" => linearStalkFunctor (f x)
local notation "T" => linearStalkFunctor x
local notation "E" => derivedExtendScalars (CommRingCat.Hom.hom (stalkMap f x))
local notation "W" => HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)

private def stalkComparison :
    Q ⋙ (S).mapDerivedCategory ⋙ E ⟶
      ((pullback f).mapHomologicalComplex (.up ℤ) ⋙ Q) ⋙ (T).mapDerivedCategory :=
  let q : (pullback f).mapHomologicalComplex (.up ℤ) ⋙ (T).mapHomologicalComplex (.up ℤ) ≅
      (S).mapHomologicalComplex (.up ℤ) ⋙ complexBaseChange (f.stalkMap x).hom :=
    NatIso.mapHomologicalComplex (pullbackCompLinearStalkIso f x) (.up ℤ)
  (associator _ _ _).inv ≫
    whiskerRight (S).mapDerivedCategoryFactors.hom _ ≫
    (associator _ _ _).hom ≫
    whiskerLeft _ (derivedExtendScalarsCounit (f.stalkMap x).hom) ≫
    (associator _ _ _).inv ≫
    whiskerRight q.inv Q ≫
    (associator _ _ _).hom ≫
    whiskerLeft _ (T).mapDerivedCategoryFactors.inv ≫
    (associator _ _ _).inv

private instance :
    ((S).mapDerivedCategory ⋙ E).IsLeftDerivedFunctor (stalkComparison f x) W := by
  apply (f.derives_pullback.comp (T).mapDerivedCategory).isLeftDerivedFunctor_of_isIso
  intro K
  erw [CochainComplex.KFlat.localizerMorphism_functor, ObjectProperty.ι_obj]
  simp only [stalkComparison, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
  infer_instance

/-- At every point the derived pullback is computed by derived extension
of scalars over the map on local rings. No boundedness, quasi-coherence
or flatness hypothesis is needed. -/
def derivedPullbackCompLinearStalkIso :
    f.derivedPullback ⋙ (T).mapDerivedCategory ≅ (S).mapDerivedCategory ⋙ E := by
  have := f.derives_pullback.isLeftDerivedFunctor_comp f.derivedPullbackComplexCounit
    (T).mapDerivedCategory
  exact leftDerivedUnique _ _
    ((associator _ _ _).inv ≫ whiskerRight f.derivedPullbackComplexCounit (T).mapDerivedCategory)
    (stalkComparison f x) W

/-- The comparison intertwines the derived counits with ordinary stalkwise base change. -/
@[reassoc]
theorem derivedPullbackCompLinearStalkIso_hom_app_fac (K : CochainComplex Y.Modules ℤ) :
    (f.derivedPullbackCompLinearStalkIso x).hom.app (Q.obj K) ≫
      (E).map ((S).mapDerivedCategoryFactors.hom.app K) ≫
      (derivedExtendScalarsCounit (f.stalkMap x).hom).app
        (((S).mapHomologicalComplex (.up ℤ)).obj K) ≫
      Q.map ((NatIso.mapHomologicalComplex (pullbackCompLinearStalkIso f x) (.up ℤ)).inv.app K) ≫
      (T).mapDerivedCategoryFactors.inv.app (((pullback f).mapHomologicalComplex (.up ℤ)).obj K) =
    (T).mapDerivedCategory.map (f.derivedPullbackComplexCounit.app K) := by
  have := f.derives_pullback.isLeftDerivedFunctor_comp f.derivedPullbackComplexCounit
    (T).mapDerivedCategory
  have he := leftDerivedNatTrans_app (f.derivedPullback ⋙ (T).mapDerivedCategory)
    ((S).mapDerivedCategory ⋙ E)
    ((associator _ _ _).inv ≫ whiskerRight f.derivedPullbackComplexCounit (T).mapDerivedCategory)
    (stalkComparison f x) W (𝟙 _) K
  simpa only [derivedPullbackCompLinearStalkIso, leftDerivedUnique, leftDerivedNatIso,
    stalkComparison, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    associator_inv_app, associator_hom_app, NatTrans.id_app, Category.id_comp,
    Category.comp_id, Iso.refl_hom] using he

@[reassoc (attr := simp)]
theorem derivedPullbackCompLinearStalkIso_inv_app_comp (K : CochainComplex Y.Modules ℤ) :
    (f.derivedPullbackCompLinearStalkIso x).inv.app (Q.obj K) ≫
      (T).mapDerivedCategory.map (f.derivedPullbackComplexCounit.app K) =
    (E).map ((S).mapDerivedCategoryFactors.hom.app K) ≫
      (derivedExtendScalarsCounit (f.stalkMap x).hom).app
        (((S).mapHomologicalComplex (.up ℤ)).obj K) ≫
      Q.map ((NatIso.mapHomologicalComplex (pullbackCompLinearStalkIso f x) (.up ℤ)).inv.app K) ≫
      (T).mapDerivedCategoryFactors.inv.app
        (((pullback f).mapHomologicalComplex (.up ℤ)).obj K) := by
  rw [← f.derivedPullbackCompLinearStalkIso_hom_app_fac x K, Iso.inv_hom_id_app_assoc]

/-- On complexes where the stalk computes scalar extension, the forward
comparison can be read directly from the two counits. -/
@[reassoc, simp]
theorem derivedPullbackCompLinearStalkIso_hom_app (K : CochainComplex Y.Modules ℤ)
    [IsIso ((derivedExtendScalarsCounit (f.stalkMap x).hom).app
      (((S).mapHomologicalComplex (.up ℤ)).obj K))] :
    (f.derivedPullbackCompLinearStalkIso x).hom.app (Q.obj K) =
      (T).mapDerivedCategory.map (f.derivedPullbackComplexCounit.app K) ≫
      (T).mapDerivedCategoryFactors.hom.app (((pullback f).mapHomologicalComplex (.up ℤ)).obj K) ≫
      Q.map ((NatIso.mapHomologicalComplex (pullbackCompLinearStalkIso f x) (.up ℤ)).hom.app K) ≫
      inv ((derivedExtendScalarsCounit (f.stalkMap x).hom).app
        (((S).mapHomologicalComplex (.up ℤ)).obj K)) ≫
      (E).map ((S).mapDerivedCategoryFactors.inv.app K) := by
  rw [← f.derivedPullbackCompLinearStalkIso_hom_app_fac x K]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Q.map_comp_assoc, Iso.inv_hom_id_app]
  erw [Q.map_id, Category.id_comp, IsIso.hom_inv_id_assoc, ← Functor.map_comp,
    Iso.hom_inv_id_app, (E).map_id, Category.comp_id]

end AlgebraicGeometry.Scheme.Hom
