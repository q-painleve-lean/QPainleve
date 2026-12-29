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
    [HasDerivedCategory.{w} (Spec R).Modules] (K : DerivedCategory (ModuleCat.{u} R))

variable {S : CommRingCat.{u}} [HasDerivedCategory (Spec S).Modules]

/-- Affine flat pullback of a derived associated sheaf is computed by
derived extension of scalars on its module complex. -/
theorem nonempty_mapDerivedCategory_pullback_tilde_iso (φ : R ⟶ S) [Flat (Spec.map φ)]
    [HasDerivedCategory (ModuleCat.{u} S)] :
    Nonempty (((Scheme.Modules.pullback (Spec.map φ)).mapDerivedCategory.obj
      ((tilde.functor R).mapDerivedCategory.obj K)) ≅
        (tilde.functor S).mapDerivedCategory.obj ((derivedExtendScalars φ.hom).obj K)) := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (Flat.SpecMap_iff.mp (inferInstance : Flat (Spec.map φ)))
  exact ⟨(Functor.mapDerivedCategoryCompIso _ _).app K ≪≫
    (NatIso.mapDerivedCategory (tildeFunctorCompPullbackIso φ)).app K ≪≫
    ((Functor.mapDerivedCategoryCompIso _ _).app K).symm ≪≫
    (tilde.functor S).mapDerivedCategory.mapIso
      (φ.hom.derivedExtendScalarsIsoMapDerivedCategory.app K).symm⟩

/-- Recover the extended module complex by applying derived global sections
to any presentation of the pullback. -/
theorem nonempty_derivedModuleSpecΓFunctor_iso_derivedExtendScalars (φ : R ⟶ S)
    [Flat (Spec.map φ)] [HasDerivedCategory (ModuleCat.{u} S)]
    {L : DerivedCategory (Spec S).Modules}
    (e : L ≅ (Scheme.Modules.pullback (Spec.map φ)).mapDerivedCategory.obj
      ((tilde.functor R).mapDerivedCategory.obj K)) :
    Nonempty ((derivedModuleSpecΓFunctor S).obj L ≅ (derivedExtendScalars φ.hom).obj K) := by
  obtain ⟨d⟩ := nonempty_mapDerivedCategory_pullback_tilde_iso K φ
  exact ⟨(derivedModuleSpecΓFunctor S).mapIso (e ≪≫ d) ≪≫
    (asIso ((tildeDerivedAdjunction S).unit.app ((derivedExtendScalars φ.hom).obj K))).symm⟩

end AlgebraicGeometry.Scheme.Modules
