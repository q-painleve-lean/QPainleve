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
    [IsOpenImmersion i] [IsOpenImmersion j] [Flat f] [Flat g]

include sq

/-- Flat pullback commutes with restriction around any commuting square of opens. -/
theorem nonempty_derivedRestrict_mapDerivedCategory_pullback_iso (K : DerivedCategory X.Modules) :
    Nonempty (j.derivedRestrict.obj ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) ≅
      (Scheme.Modules.pullback g).mapDerivedCategory.obj (i.derivedRestrict.obj K)) := by
  let e := Functor.isoWhiskerLeft (Scheme.Modules.pullback f) (restrictFunctorIsoPullback j) ≪≫
    pullbackCompIsoOfCommSq sq ≪≫
    Functor.isoWhiskerRight (restrictFunctorIsoPullback i).symm (Scheme.Modules.pullback g)
  exact ⟨(Functor.mapDerivedCategoryCompIso _ _).app K ≪≫
    (NatIso.mapDerivedCategory e).app K ≪≫
    ((Functor.mapDerivedCategoryCompIso _ _).app K).symm⟩

end CategoryTheory.CommSq
