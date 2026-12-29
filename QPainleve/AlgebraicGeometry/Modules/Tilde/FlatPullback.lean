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

/-- Derived global sections after flat pullback of an associated sheaf
recover derived scalar extension, naturally in the module complex. -/
noncomputable def derivedModuleSpecΓFunctorIsoDerivedExtendScalars (φ : R ⟶ S)
    [Flat (Spec.map φ)] [HasDerivedCategory (ModuleCat.{u} S)] :
    (tilde.functor R).mapDerivedCategory ⋙
      (Scheme.Modules.pullback (Spec.map φ)).mapDerivedCategory ⋙ derivedModuleSpecΓFunctor S ≅
      derivedExtendScalars φ.hom :=
  Functor.isoWhiskerRight (mapDerivedCategoryPullbackTildeIso φ) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (derivedExtendScalars φ.hom)
      (asIso (tildeDerivedAdjunction S).unit).symm ≪≫
    Functor.rightUnitor _

end AlgebraicGeometry.Scheme.Modules
