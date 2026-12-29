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

variable [IsOpenImmersion i] [IsOpenImmersion j]

/-- Flat pullback commutes with restriction around any commuting square of opens. -/
noncomputable def derivedRestrictMapDerivedCategoryPullbackIso :
    (Scheme.Modules.pullback f).mapDerivedCategory ⋙ j.derivedRestrict ≅
      i.derivedRestrict ⋙ (Scheme.Modules.pullback g).mapDerivedCategory :=
  Functor.isoWhiskerLeft _ (NatIso.mapDerivedCategory (restrictFunctorIsoPullback j)) ≪≫
    sq.mapDerivedCategoryPullbackCompIso ≪≫
    Functor.isoWhiskerRight (NatIso.mapDerivedCategory (restrictFunctorIsoPullback i)).symm _

end CategoryTheory.CommSq
