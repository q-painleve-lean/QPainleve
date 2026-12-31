/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Basic
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import QPainleve.Algebra.Homology.DerivedCategory.LeftDerivedFunctor.Square
import TauCeti.AlgebraicGeometry.Modules.Tilde.KFlat

/-! # Derived pullback of associated sheaves on affine schemes -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory CochainComplex
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w v' w'

namespace CommRingCat.Hom

variable {R S : CommRingCat.{u}} [HasDerivedCategory.{v} (ModuleCat.{u} R)]
    [HasDerivedCategory.{w} (ModuleCat.{u} S)]
    [HasDerivedCategory.{v'} (Spec R).Modules] [HasDerivedCategory.{w'} (Spec S).Modules]
    (φ : R ⟶ S)

local notation "T" R:arg => Functor.mapDerivedCategory (tilde.functor R)
local notation "A" R:arg => Functor.mapHomologicalComplex (tilde.functor R) (ComplexShape.up ℤ)
local notation "L" => Scheme.Hom.derivedPullback (Spec.map φ)
local notation "E" => derivedExtendScalars (CommRingCat.Hom.hom φ)

private instance : (E ⋙ T S).IsLeftDerivedFunctor
    ((associator _ _ _).inv ≫ whiskerRight (derivedExtendScalarsCounit φ.hom) (T S))
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ)) :=
  isLeftDerivedFunctor_comp_of_isLeftDerivedFunctor_extendScalars φ.hom
    Q (Localization.inverts _ _)
    (derivedExtendScalarsCounit φ.hom) (T S)

private def tildePullbackComparison : T R ⋙ L ⟶ E ⋙ T S :=
  leftDerivedSquareComparison _ _ (tildeFunctorCompPullbackIso φ)
    (derivedExtendScalarsCounit φ.hom) (Spec.map φ).derivedPullbackComplexCounit

private instance : IsIso φ.tildePullbackComparison := by
  apply isIso_leftDerivedSquareComparison _ _ (tildeFunctorCompPullbackIso φ)
    (derivedExtendScalarsCounit φ.hom) (Spec.map φ).derivedPullbackComplexCounit
  intro K
  let F := CategoryTheory.forget (ModuleCat.{u} R) ⋙ ModuleCat.free R
  let π := (kFlatResolutionNatTrans F (ModuleCat.adj R).counit).app (Q.objPreimage K)
  exact ⟨_, ⟨asIso (Q.map π) ≪≫ Q.objObjPreimageIso K⟩, inferInstance, inferInstance⟩

/-- On a spectrum, arbitrary derived pullback of an associated sheaf
is computed by derived extension of scalars on the module complex. -/
def derivedTildeCompDerivedPullbackIso : T R ⋙ L ≅ E ⋙ T S :=
  asIso φ.tildePullbackComparison

@[reassoc (attr := simp)]
theorem derivedTildeCompDerivedPullbackIso_hom_app_comp (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    φ.derivedTildeCompDerivedPullbackIso.hom.app (Q.obj K) ≫
      (T S).map ((derivedExtendScalarsCounit φ.hom).app K) =
    (L).map ((tilde.functor R).mapDerivedCategoryFactors.hom.app K) ≫
      (Spec.map φ).derivedPullbackComplexCounit.app ((A R).obj K) ≫
      Q.map ((NatIso.mapHomologicalComplex (tildeFunctorCompPullbackIso φ) (.up ℤ)).hom.app K) ≫
      (tilde.functor S).mapDerivedCategoryFactors.inv.app ((complexBaseChange φ.hom).obj K) := by
  exact leftDerivedSquareComparison_app_comp _ _ (tildeFunctorCompPullbackIso φ)
    (derivedExtendScalarsCounit φ.hom) (Spec.map φ).derivedPullbackComplexCounit K

@[reassoc, simp]
theorem derivedTildeCompDerivedPullbackIso_inv_app (K : CochainComplex (ModuleCat.{u} R) ℤ)
    [IsIso ((Spec.map φ).derivedPullbackComplexCounit.app ((A R).obj K))] :
    φ.derivedTildeCompDerivedPullbackIso.inv.app (Q.obj K) =
      (T S).map ((derivedExtendScalarsCounit φ.hom).app K) ≫
      (tilde.functor S).mapDerivedCategoryFactors.hom.app ((complexBaseChange φ.hom).obj K) ≫
      Q.map ((NatIso.mapHomologicalComplex (tildeFunctorCompPullbackIso φ) (.up ℤ)).inv.app K) ≫
      inv ((Spec.map φ).derivedPullbackComplexCounit.app ((A R).obj K)) ≫
      (L).map ((tilde.functor R).mapDerivedCategoryFactors.inv.app K) := by
  rw [← cancel_epi (φ.derivedTildeCompDerivedPullbackIso.hom.app (Q.obj K)),
    Iso.hom_inv_id_app, derivedTildeCompDerivedPullbackIso_hom_app_comp_assoc]
  simp only [Iso.inv_hom_id_app_assoc, ← Q.map_comp_assoc, Iso.hom_inv_id_app]
  erw [Q.map_id, Category.id_comp, IsIso.hom_inv_id_assoc, ← Functor.map_comp,
    Iso.hom_inv_id_app, (L).map_id]
  rfl

end CommRingCat.Hom
