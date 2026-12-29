/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Basic
public import QPainleve.Algebra.Category.ModuleCat.Functor.IterateColimit.Complex
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.IterateColimit
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatInDegree.Colimit

/-! # Flat cofibres of the legs of a derived iterate colimit -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u v w

namespace CategoryTheory.NatTrans

variable {C R : Type*} [Category* C] [Abelian C] [CommRing R]
    [HasDerivedCategory.{v} C] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {F G : C ⥤ ModuleCat.{u} R} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G]

variable {d : ℤ}

/-- A flat cofiber for one turn of the loop gives a flat cofiber for each map
to the localization. Neither endpoint has to be concentrated in one degree. -/
theorem trW_iterateColimitι_mapDerivedCategory_app (τ : F ⟶ F)
    (X : DerivedCategory C) (h : (flatInDegree R d).trW (τ.mapDerivedCategory.app X))
    (n : ℕ) :
    (flatInDegree R d).trW ((τ.iterateColimitι n).mapDerivedCategory.app X) := by
  rw [(flatInDegree R d).trW.mapDerivedCategory_app_iff _ (Q.objObjPreimageIso X)] at h ⊢
  rw [← iterateColimitComplexCocone_ι_app, Functor.map_comp,
    (flatInDegree R d).trW.cancel_right_of_respectsIso]
  refine (τ.isColimitIterateColimitComplexCocone (Q.objPreimage X)).trW_ι_of_succ ?_ n
  intro j
  rw [Functor.ofSequence_map_homOfLE_succ]
  exact h

variable (τ : F ⟶ F) (σ : G ⟶ G) (f : F ⟶ G) (hf : f ≫ σ = τ ≫ f)
    (X : DerivedCategory C)

/-- In a localization square it suffices to check a single turn of the loop. -/
theorem trW_mapDerivedCategory_app_of_isIso_mapIterateColimit
    (hσ : IsIso (σ.mapDerivedCategory.app X))
    (hf' : IsIso ((τ.mapIterateColimit σ f hf).mapDerivedCategory.app X))
    {d : ℤ} (h : (flatInDegree R d).trW (τ.mapDerivedCategory.app X)) :
    (flatInDegree R d).trW (f.mapDerivedCategory.app X) :=
  (τ.mapDerivedCategory_app_iff_iterateColimitι σ f hf X hσ hf' _).mpr
    (τ.trW_iterateColimitι_mapDerivedCategory_app X h 0)

end CategoryTheory.NatTrans
