/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict

/-! # Restriction and flat pullback of a derived object -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v₁ v₂ v₃ v₄

namespace CategoryTheory.CommSq

variable {X Y U V : Scheme.{u}} [HasDerivedCategory.{v₁} X.Modules]
    [HasDerivedCategory.{v₂} Y.Modules] [HasDerivedCategory.{v₃} U.Modules]
    [HasDerivedCategory.{v₄} V.Modules]
    {j : V ⟶ Y} {i : U ⟶ X} {f : Y ⟶ X} {g : V ⟶ U} (sq : CommSq j g f i)
    [Flat f] [Flat g]

include sq

/-- Iterated derived pullbacks along the two paths of a flat commuting square agree. -/
noncomputable def mapDerivedCategoryPullbackCompIso [Flat i] [Flat j] :
    (Scheme.Modules.pullback f).mapDerivedCategory ⋙
      (Scheme.Modules.pullback j).mapDerivedCategory ≅
    (Scheme.Modules.pullback i).mapDerivedCategory ⋙
      (Scheme.Modules.pullback g).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (pullbackCompIsoOfCommSq sq) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm

@[reassoc] theorem mapDerivedCategoryPullbackCompIso_hom_app [Flat i] [Flat j]
    (K : DerivedCategory X.Modules) :
    sq.mapDerivedCategoryPullbackCompIso.hom.app K =
      (Functor.mapDerivedCategoryCompIso (Scheme.Modules.pullback f)
        (Scheme.Modules.pullback j)).hom.app K ≫
      (NatIso.mapDerivedCategory (pullbackCompIsoOfCommSq sq)).hom.app K ≫
      (Functor.mapDerivedCategoryCompIso (Scheme.Modules.pullback i)
        (Scheme.Modules.pullback g)).inv.app K := by
  simp [mapDerivedCategoryPullbackCompIso]

@[reassoc] theorem mapDerivedCategoryPullbackCompIso_inv_app [Flat i] [Flat j]
    (K : DerivedCategory X.Modules) :
    sq.mapDerivedCategoryPullbackCompIso.inv.app K =
      (Functor.mapDerivedCategoryCompIso (Scheme.Modules.pullback i)
        (Scheme.Modules.pullback g)).hom.app K ≫
      (NatIso.mapDerivedCategory (pullbackCompIsoOfCommSq sq)).inv.app K ≫
      (Functor.mapDerivedCategoryCompIso (Scheme.Modules.pullback f)
        (Scheme.Modules.pullback j)).inv.app K := by
  simp [mapDerivedCategoryPullbackCompIso]

variable [IsOpenImmersion i] [IsOpenImmersion j]

/-- Flat pullback commutes with restriction around any commuting square of opens. -/
noncomputable def mapDerivedCategoryPullbackCompDerivedRestrictIso :
    (Scheme.Modules.pullback f).mapDerivedCategory ⋙ j.derivedRestrict ≅
      i.derivedRestrict ⋙ (Scheme.Modules.pullback g).mapDerivedCategory :=
  Functor.isoWhiskerLeft _ (NatIso.mapDerivedCategory (restrictFunctorIsoPullback j)) ≪≫
    sq.mapDerivedCategoryPullbackCompIso ≪≫
    Functor.isoWhiskerRight (NatIso.mapDerivedCategory (restrictFunctorIsoPullback i)).symm _

@[reassoc] theorem mapDerivedCategoryPullbackCompDerivedRestrictIso_hom_app
    (K : DerivedCategory X.Modules) :
    sq.mapDerivedCategoryPullbackCompDerivedRestrictIso.hom.app K =
      (NatIso.mapDerivedCategory (restrictFunctorIsoPullback j)).hom.app
        ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) ≫
      sq.mapDerivedCategoryPullbackCompIso.hom.app K ≫
      (Scheme.Modules.pullback g).mapDerivedCategory.map
        ((NatIso.mapDerivedCategory (restrictFunctorIsoPullback i)).inv.app K) := by
  simp [mapDerivedCategoryPullbackCompDerivedRestrictIso]

@[reassoc] theorem mapDerivedCategoryPullbackCompDerivedRestrictIso_inv_app
    (K : DerivedCategory X.Modules) :
    sq.mapDerivedCategoryPullbackCompDerivedRestrictIso.inv.app K =
      (Scheme.Modules.pullback g).mapDerivedCategory.map
        ((NatIso.mapDerivedCategory (restrictFunctorIsoPullback i)).hom.app K) ≫
      sq.mapDerivedCategoryPullbackCompIso.inv.app K ≫
      (NatIso.mapDerivedCategory (restrictFunctorIsoPullback j)).inv.app
        ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) := by
  simp [mapDerivedCategoryPullbackCompDerivedRestrictIso]

end CategoryTheory.CommSq
