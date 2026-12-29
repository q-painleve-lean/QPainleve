/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import TauCeti.Algebra.Homology.Ext.Basic

/-! # Transport of bijective Ext comparisons -/

public section

open CategoryTheory.Abelian CategoryTheory.Limits

universe w w' w''

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [HasExt.{w} C] [HasExt.{w'} D] [HasExt.{w''} E]
  {F G : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Bijectivity of the comparison on Ext is invariant under natural isomorphism. -/
theorem mapExt_bijective_iff_of_natIso (e : F ≅ G) (X Y : C) (n : ℕ) :
    Function.Bijective (F.mapExtAddHom.{w, w'} X Y n) ↔
      Function.Bijective (G.mapExtAddHom.{w, w'} X Y n) := by
  let i := TauCeti.extAddEquivOfIso (e.app X) (e.app Y) n
  rw [← Function.Bijective.of_comp_iff' i.bijective]
  suffices ⇑i ∘ F.mapExtAddHom X Y n = G.mapExtAddHom X Y n by rw [this]
  funext x
  simp [i, Ext.mapExactFunctor_comp_mk₀_natTransApp]

/-- Bijectivity of the comparison on Ext is invariant under isomorphisms of its arguments. -/
theorem mapExt_bijective_iff_of_iso (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {X X' Y Y' : C} (i : X ≅ X') (j : Y ≅ Y') (n : ℕ) :
    Function.Bijective (F.mapExtAddHom.{w, w'} X Y n) ↔
      Function.Bijective (F.mapExtAddHom.{w, w'} X' Y' n) := by
  let e := TauCeti.extAddEquivOfIso i j n
  let f := TauCeti.extAddEquivOfIso (F.mapIso i) (F.mapIso j) n
  rw [← Function.Bijective.of_comp_iff' f.bijective, ← Function.Bijective.of_comp_iff
    (F.mapExtAddHom X' Y' n) e.bijective]
  apply iff_of_eq
  congr 1
  funext x
  simp [e, f, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

/-- The comparison for a composite is the composite of the two comparison maps. -/
theorem mapExtAddHom_comp (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (X Y : C) (n : ℕ) :
    (F ⋙ G).mapExtAddHom.{w, w''} X Y n =
      (G.mapExtAddHom.{w', w''} (F.obj X) (F.obj Y) n).comp (F.mapExtAddHom X Y n) := by
  ext x
  exact Ext.comp_mapExactFunctor x F G

end CategoryTheory.Functor
