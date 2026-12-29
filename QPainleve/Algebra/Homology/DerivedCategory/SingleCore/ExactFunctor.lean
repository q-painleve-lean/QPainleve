/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.SingleCore.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly

/-! # Exact functors and descent for objects concentrated in a single degree -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe w w' v v' u u'

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {P : ObjectProperty (Core C)} (n : ℤ)

section

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
    (Q : ObjectProperty (Core D))
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Test the image of a complex using only the ordinary functor on cohomology. -/
theorem singleCore_mapDerivedCategory_iff [Q.IsClosedUnderIsomorphisms]
    (K : Core (DerivedCategory C)) :
    Q.singleCore n (F.mapDerivedCategory.core.obj K) ↔
      (∀ j : ℤ, j ≠ n → IsZero (F.obj ((homologyFunctor C j).obj K.of))) ∧
        Q (F.core.obj ((homologyFunctor C n).core.obj K)) := by
  rw [singleCore_iff]
  refine and_congr (forall_congr' fun j ↦ forall_congr' fun _ ↦ ?_) ?_
  · exact ((F.mapDerivedCategoryCompHomologyFunctorIso j).app K.of).isZero_iff
  exact Q.prop_iff_of_iso (Core.isoMk ((F.mapDerivedCategoryCompHomologyFunctorIso n).app K.of))

variable {n Q F}

theorem singleCore.mapDerivedCategory
    (hF : ∀ M, P M → Q (F.core.obj M))
    {K : Core (DerivedCategory C)} (hK : P.singleCore n K) :
    Q.singleCore n (F.mapDerivedCategory.core.obj K) := by
  obtain ⟨M, hM, ⟨e⟩⟩ := (P.singleCore_iff_exists n K).mp hK
  exact (Q.singleCore_iff_exists n _).mpr ⟨F.obj M, hF _ hM,
    ⟨F.mapDerivedCategory.mapIso e ≪≫ (F.mapDerivedCategorySingleFunctor n).app M⟩⟩

end

variable {I : Type*} {D : I → Type u'} [∀ i, Category.{v'} (D i)] [∀ i, Abelian (D i)]
    [∀ i, HasDerivedCategory.{w'} (D i)] [P.IsClosedUnderIsomorphisms]
    (Q : ∀ i, ObjectProperty (Core (D i))) [∀ i, (Q i).IsClosedUnderIsomorphisms]
    {F : ∀ i, C ⥤ D i} [∀ i, (F i).Additive]
    [∀ i, PreservesFiniteLimits (F i)]
    [∀ i, PreservesFiniteColimits (F i)]

/-- To descend a presentation in degree `n` it suffices to descend the property
of the single cohomology object in that degree. The other degrees are detected
by joint faithfulness. -/
theorem singleCore_iff_of_jointlyFaithful (hF : JointlyFaithful F)
    (K : Core (DerivedCategory C))
    (hP : P ((homologyFunctor C n).core.obj K) ↔
      ∀ i, Q i ((F i).core.obj ((homologyFunctor C n).core.obj K))) :
    P.singleCore n K ↔ ∀ i, (Q i).singleCore n ((F i).mapDerivedCategory.core.obj K) := by
  simp only [singleCore_mapDerivedCategory_iff, P.singleCore_iff, hP, forall_and]
  refine and_congr_left' ⟨fun h i j hj ↦ (F i).map_isZero (h j hj), fun h j hj ↦ ?_⟩
  rw [IsZero.iff_id_eq_zero]
  exact hF.map_injective fun i ↦ by
    rw [Functor.map_id, Functor.map_zero]
    exact (h i j hj).eq_of_src _ _

end CategoryTheory.ObjectProperty
