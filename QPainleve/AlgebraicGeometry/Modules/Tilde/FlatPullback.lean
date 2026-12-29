/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-! # Flat pullback of a derived associated sheaf -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}} [HasDerivedCategory.{v} (ModuleCat.{u} R)]
    [HasDerivedCategory.{w} (Spec R).Modules]

variable {S : CommRingCat.{u}} [HasDerivedCategory (Spec S).Modules]

/-- Affine flat pullback of a derived associated sheaf is computed by
derived extension of scalars on its module complex. -/
noncomputable def mapDerivedCategoryPullbackTildeIso (φ : R ⟶ S) [Flat (Spec.map φ)]
    [HasDerivedCategory (ModuleCat.{u} S)] :
    (tilde.functor R).mapDerivedCategory ⋙
      (Scheme.Modules.pullback (Spec.map φ)).mapDerivedCategory ≅
      derivedExtendScalars φ.hom ⋙ (tilde.functor S).mapDerivedCategory := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (Flat.SpecMap_iff.mp (inferInstance : Flat (Spec.map φ)))
  exact Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (tildeFunctorCompPullbackIso φ) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm ≪≫
    Functor.isoWhiskerRight φ.hom.derivedExtendScalarsIsoMapDerivedCategory.symm _

@[reassoc] theorem mapDerivedCategoryPullbackTildeIso_hom_app (φ : R ⟶ S)
    [Flat (Spec.map φ)] [HasDerivedCategory (ModuleCat.{u} S)]
    (K : DerivedCategory (ModuleCat.{u} R)) :
    letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (Flat.SpecMap_iff.mp (inferInstance : Flat (Spec.map φ)))
    (mapDerivedCategoryPullbackTildeIso φ).hom.app K =
      (Functor.mapDerivedCategoryCompIso (tilde.functor R)
        (Scheme.Modules.pullback (Spec.map φ))).hom.app K ≫
      (NatIso.mapDerivedCategory (tildeFunctorCompPullbackIso φ)).hom.app K ≫
      (Functor.mapDerivedCategoryCompIso (ModuleCat.extendScalars φ.hom)
        (tilde.functor S)).inv.app K ≫
      (tilde.functor S).mapDerivedCategory.map
        (φ.hom.derivedExtendScalarsIsoMapDerivedCategory.inv.app K) := by
  simp [mapDerivedCategoryPullbackTildeIso]

@[reassoc] theorem mapDerivedCategoryPullbackTildeIso_inv_app (φ : R ⟶ S)
    [Flat (Spec.map φ)] [HasDerivedCategory (ModuleCat.{u} S)]
    (K : DerivedCategory (ModuleCat.{u} R)) :
    letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (Flat.SpecMap_iff.mp (inferInstance : Flat (Spec.map φ)))
    (mapDerivedCategoryPullbackTildeIso φ).inv.app K =
      (tilde.functor S).mapDerivedCategory.map
        (φ.hom.derivedExtendScalarsIsoMapDerivedCategory.hom.app K) ≫
      (Functor.mapDerivedCategoryCompIso (ModuleCat.extendScalars φ.hom)
        (tilde.functor S)).hom.app K ≫
      (NatIso.mapDerivedCategory (tildeFunctorCompPullbackIso φ)).inv.app K ≫
      (Functor.mapDerivedCategoryCompIso (tilde.functor R)
        (Scheme.Modules.pullback (Spec.map φ))).inv.app K := by
  simp [mapDerivedCategoryPullbackTildeIso]

/-- Derived global sections after flat pullback of an associated sheaf
recover derived scalar extension, naturally in the module complex. -/
noncomputable def mapDerivedCategoryPullbackTildeCompDerivedModuleSpecΓFunctorIso (φ : R ⟶ S)
    [Flat (Spec.map φ)] [HasDerivedCategory (ModuleCat.{u} S)] :
    (tilde.functor R).mapDerivedCategory ⋙
      (Scheme.Modules.pullback (Spec.map φ)).mapDerivedCategory ⋙ derivedModuleSpecΓFunctor S ≅
      derivedExtendScalars φ.hom :=
  Functor.isoWhiskerRight (mapDerivedCategoryPullbackTildeIso φ) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (derivedExtendScalars φ.hom)
      (asIso (tildeDerivedAdjunction S).unit).symm ≪≫
    Functor.rightUnitor _

@[reassoc] theorem mapDerivedCategoryPullbackTildeCompDerivedModuleSpecΓFunctorIso_hom_app
    (φ : R ⟶ S)
    [Flat (Spec.map φ)] [HasDerivedCategory (ModuleCat.{u} S)]
    (K : DerivedCategory (ModuleCat.{u} R)) :
    (mapDerivedCategoryPullbackTildeCompDerivedModuleSpecΓFunctorIso φ).hom.app K =
      (derivedModuleSpecΓFunctor S).map ((mapDerivedCategoryPullbackTildeIso φ).hom.app K) ≫
      (asIso (tildeDerivedAdjunction S).unit).inv.app ((derivedExtendScalars φ.hom).obj K) := by
  simp [mapDerivedCategoryPullbackTildeCompDerivedModuleSpecΓFunctorIso]

@[reassoc] theorem mapDerivedCategoryPullbackTildeCompDerivedModuleSpecΓFunctorIso_inv_app
    (φ : R ⟶ S)
    [Flat (Spec.map φ)] [HasDerivedCategory (ModuleCat.{u} S)]
    (K : DerivedCategory (ModuleCat.{u} R)) :
    (mapDerivedCategoryPullbackTildeCompDerivedModuleSpecΓFunctorIso φ).inv.app K =
      (asIso (tildeDerivedAdjunction S).unit).hom.app ((derivedExtendScalars φ.hom).obj K) ≫
      (derivedModuleSpecΓFunctor S).map ((mapDerivedCategoryPullbackTildeIso φ).inv.app K) := by
  simp [mapDerivedCategoryPullbackTildeCompDerivedModuleSpecΓFunctorIso]

end AlgebraicGeometry.Scheme.Modules
