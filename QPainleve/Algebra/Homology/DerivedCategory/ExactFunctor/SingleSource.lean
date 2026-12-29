/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.CohomologyRange
import QPainleve.Algebra.Homology.DerivedCategory.Ext.Map
import TauCeti.Algebra.Homology.Ext.Basic

/-! # Comparing morphisms out of a single object -/

public section

namespace CategoryTheory.Functor

open Limits _root_.DerivedCategory

universe w w' t t' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{t'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [HasExt.{w} C] [HasExt.{w'} D]

/-- To compare maps from a single object in degree `b` to a bounded-below
complex, compare Ext into its cohomology up through degree `b`. -/
theorem mapDerivedCategory_map_bijective_singleFunctor_of_isGE
    (M : C) {Y : DerivedCategory C} (a b : ℤ) [Y.IsGE a]
    (h : ∀ j ∈ Set.Icc a b, ∀ n : ℕ,
      Function.Bijective (F.mapExtAddHom M ((homologyFunctor C j).obj Y) n)) :
    Function.Bijective (F.mapDerivedCategory.map : ((singleFunctor C b).obj M ⟶ Y) → _) := by
  apply F.mapDerivedCategory_map_bijective_of_mapExt_homologyFunctor a b
  intro i _ j hj n
  by_cases hi : i = b
  · subst i
    exact (F.mapExt_bijective_iff_of_iso ((singleFunctorCompHomologyFunctorIso C b).app M)
      (Iso.refl _) n).mpr (h j hj n)
  · have hz := isZero_homologyFunctor_obj_singleFunctor_obj M hi
    have := TauCeti.subsingleton_ext_of_isZero_left.{w} hz ((homologyFunctor C j).obj Y) n
    have := TauCeti.subsingleton_ext_of_isZero_left.{w'} (F.map_isZero hz)
      (F.obj ((homologyFunctor C j).obj Y)) n
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

end CategoryTheory.Functor
