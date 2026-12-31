/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Tilde.DerivedPullback
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Adjunction
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine

/-! # Derived global sections over a change of affine base -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent
open AlgebraicGeometry.Scheme.Modules

universe u v w v' w'

namespace CommRingCat.Hom

variable {R S : CommRingCat.{u}} [HasDerivedCategory.{v} (ModuleCat.{u} R)]
    [HasDerivedCategory.{w} (ModuleCat.{u} S)]
    [HasDerivedCategory.{v'} (Spec R).Modules] [HasDerivedCategory.{w'} (Spec S).Modules]
    (φ : R ⟶ S)

/-- Derived sections of a total direct image along a map of spectra are
the original derived sections with scalars restricted. No hypothesis on
the cohomology sheaves or the ring map is needed. -/
def totalDirectImageCompDerivedModuleSpecΓFunctorIso :
    (Spec.map φ).totalDirectImage ⋙ derivedModuleSpecΓFunctor R ≅
      derivedModuleSpecΓFunctor S ⋙ (ModuleCat.restrictScalars φ.hom).mapDerivedCategory :=
  conjugateIsoEquiv ((tildeDerivedAdjunction R).comp
    (Spec.map φ).derivedPullbackTotalDirectImageAdjunction)
    ((derivedExtendScalarsAdj φ.hom).comp (tildeDerivedAdjunction S))
    φ.derivedTildeCompDerivedPullbackIso.symm

@[simp] theorem conjugateEquiv_derivedTildeCompDerivedPullbackIso_inv :
    conjugateEquiv ((tildeDerivedAdjunction R).comp
      (Spec.map φ).derivedPullbackTotalDirectImageAdjunction)
      ((derivedExtendScalarsAdj φ.hom).comp (tildeDerivedAdjunction S))
      φ.derivedTildeCompDerivedPullbackIso.inv =
        φ.totalDirectImageCompDerivedModuleSpecΓFunctorIso.hom := by
  simp [totalDirectImageCompDerivedModuleSpecΓFunctorIso]

@[simp] theorem conjugateEquiv_derivedTildeCompDerivedPullbackIso_hom :
    conjugateEquiv ((derivedExtendScalarsAdj φ.hom).comp (tildeDerivedAdjunction S))
      ((tildeDerivedAdjunction R).comp (Spec.map φ).derivedPullbackTotalDirectImageAdjunction)
      φ.derivedTildeCompDerivedPullbackIso.hom =
        φ.totalDirectImageCompDerivedModuleSpecΓFunctorIso.inv := by
  simp [totalDirectImageCompDerivedModuleSpecΓFunctorIso]

/-- Pulling back an associated complex and taking derived sections computes
derived scalar extension along an arbitrary ring map. -/
def derivedTildeCompDerivedPullbackCompDerivedModuleSpecΓFunctorIso :
    (tilde.functor R).mapDerivedCategory ⋙ (Spec.map φ).derivedPullback ⋙
      derivedModuleSpecΓFunctor S ≅ derivedExtendScalars φ.hom :=
  (associator _ _ _).symm ≪≫
    isoWhiskerRight φ.derivedTildeCompDerivedPullbackIso _ ≪≫
    associator _ _ _ ≪≫
    isoWhiskerLeft _ (asIso (tildeDerivedAdjunction S).unit).symm ≪≫
    rightUnitor _

@[reassoc, simp]
theorem derivedTildeCompDerivedPullbackCompDerivedModuleSpecΓFunctorIso_hom_app
    (K : DerivedCategory (ModuleCat.{u} R)) :
    φ.derivedTildeCompDerivedPullbackCompDerivedModuleSpecΓFunctorIso.hom.app K =
      (derivedModuleSpecΓFunctor S).map (φ.derivedTildeCompDerivedPullbackIso.hom.app K) ≫
        inv ((tildeDerivedAdjunction S).unit.app ((derivedExtendScalars φ.hom).obj K)) := by
  simp [derivedTildeCompDerivedPullbackCompDerivedModuleSpecΓFunctorIso]

@[reassoc, simp]
theorem derivedTildeCompDerivedPullbackCompDerivedModuleSpecΓFunctorIso_inv_app
    (K : DerivedCategory (ModuleCat.{u} R)) :
    φ.derivedTildeCompDerivedPullbackCompDerivedModuleSpecΓFunctorIso.inv.app K =
      (tildeDerivedAdjunction S).unit.app ((derivedExtendScalars φ.hom).obj K) ≫
        (derivedModuleSpecΓFunctor S).map (φ.derivedTildeCompDerivedPullbackIso.inv.app K) := by
  simp [derivedTildeCompDerivedPullbackCompDerivedModuleSpecΓFunctorIso]

end CommRingCat.Hom
