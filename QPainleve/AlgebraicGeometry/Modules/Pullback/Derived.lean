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
theorem nonempty_mapDerivedCategory_pullback_comp_iso [Flat i] [Flat j]
    (K : DerivedCategory X.Modules) :
    Nonempty ((Scheme.Modules.pullback j).mapDerivedCategory.obj
      ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) ≅
      (Scheme.Modules.pullback g).mapDerivedCategory.obj
        ((Scheme.Modules.pullback i).mapDerivedCategory.obj K)) := by
  exact ⟨(Functor.mapDerivedCategoryCompIso _ _).app K ≪≫
    (NatIso.mapDerivedCategory (pullbackCompIsoOfCommSq sq)).app K ≪≫
    ((Functor.mapDerivedCategoryCompIso _ _).app K).symm⟩

variable [IsOpenImmersion i] [IsOpenImmersion j]

/-- Flat pullback commutes with restriction around any commuting square of opens. -/
theorem nonempty_derivedRestrict_mapDerivedCategory_pullback_iso (K : DerivedCategory X.Modules) :
    Nonempty (j.derivedRestrict.obj ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) ≅
      (Scheme.Modules.pullback g).mapDerivedCategory.obj (i.derivedRestrict.obj K)) := by
  obtain ⟨e⟩ := sq.nonempty_mapDerivedCategory_pullback_comp_iso K
  exact ⟨(NatIso.mapDerivedCategory (restrictFunctorIsoPullback j)).app _ ≪≫ e ≪≫
    (Scheme.Modules.pullback g).mapDerivedCategory.mapIso
      ((NatIso.mapDerivedCategory (restrictFunctorIsoPullback i)).app K).symm⟩

end CategoryTheory.CommSq
