/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly

/-! # Testing morphisms of exact functors and joint conservativity -/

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

open CategoryTheory.NatTrans DerivedCategory

/-- Test an isomorphism-invariant arrow property on a complex representing X. -/
theorem MorphismProperty.mapDerivedCategory_app_iff
    {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]
    (P : MorphismProperty (DerivedCategory B)) [P.RespectsIso]
    {L M : A ⥤ B} [L.Additive] [M.Additive] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] [PreservesFiniteLimits M] [PreservesFiniteColimits M]
    (f : L ⟶ M) {K : CochainComplex A ℤ} {X : DerivedCategory A}
    (e : DerivedCategory.Q.obj K ≅ X) :
    P (f.mapDerivedCategory.app X) ↔
      P (DerivedCategory.Q.map ((f.mapHomologicalComplex (.up ℤ)).app K)) := by
  rw [P.arrow_mk_iso_iff (g := f.mapDerivedCategory.app (DerivedCategory.Q.obj K))
    (Arrow.isoMk (L.mapDerivedCategory.mapIso e.symm)
      (M.mapDerivedCategory.mapIso e.symm) (f.mapDerivedCategory.naturality e.inv)),
    mapDerivedCategory_app_Q_obj, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]

end CategoryTheory
