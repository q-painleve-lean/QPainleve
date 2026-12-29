/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Comparing Ext via the derived functor

Full faithfulness on the derived categories suffices to compare Ext, even when the exact
functor does not preserve projectives or injectives.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w w' t t'

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D]
  [HasExt.{w} C] [HasExt.{w'} D]

/-- An exact functor whose induced functor on derived categories is fully faithful induces
bijections on Ext in all degrees. -/
theorem mapExt_bijective_of_fullyFaithful_mapDerivedCategory
    (hF : F.mapDerivedCategory.FullyFaithful) (X Y : C) (n : ℕ) :
    Function.Bijective (F.mapExtAddHom X Y n) := by
  let e := F.mapDerivedCategorySingleFunctor 0
  let i := (F.mapDerivedCategory.commShiftIso (n : ℤ)).app
    ((DerivedCategory.singleFunctor C 0).obj Y) ≪≫ (shiftFunctor _ (n : ℤ)).mapIso (e.app Y)
  rw [← Function.Bijective.of_comp_iff' Ext.homEquiv.bijective]
  convert! ((e.app X).homCongr i).bijective.comp
    (hF.homEquiv.bijective.comp Ext.homEquiv.bijective) using 1
  funext x
  change (x.mapExactFunctor F).hom = _
  rw [Ext.mapExactFunctor_hom]
  simp [e, i, ShiftedHom.map]

end CategoryTheory.Functor
