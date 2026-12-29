/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly

/-! # Joint conservativity on derived categories -/

public section

open CategoryTheory Limits

universe w w'

namespace CategoryTheory

/-- A jointly conservative family of exact functors induces a jointly
conservative family of functors on unbounded derived categories. -/
theorem JointlyReflectIsomorphisms.mapDerivedCategory
    {C I : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    {D : I → Type*} [∀ i, Category* (D i)] [∀ i, Abelian (D i)]
    [∀ i, HasDerivedCategory.{w'} (D i)] {F : ∀ i, C ⥤ D i}
    [∀ i, (F i).Additive] [∀ i, PreservesFiniteLimits (F i)]
    [∀ i, PreservesFiniteColimits (F i)] (hF : JointlyReflectIsomorphisms F) :
    JointlyReflectIsomorphisms (fun i ↦ (F i).mapDerivedCategory) where
  isIso f hf := by
    refine (DerivedCategory.isIso_iff _ _).mpr fun n ↦ (hF.isIso_iff _).mpr fun i ↦ ?_
    exact (NatIso.isIso_map_iff ((F i).mapDerivedCategoryCompHomologyFunctorIso n) f).mp
      ((DerivedCategory.isIso_iff _ _).mp (hf i) n)

end CategoryTheory
