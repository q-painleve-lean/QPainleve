/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Sites.Grothendieck

/-!
# Testing a universal condition over a covering family
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.GrothendieckTopology

variable {C : Type*} [Category* C] [HasPullbacks C] (J : GrothendieckTopology C)
    {Y : C} {I : Type*} {T : I → C} (f : ∀ i, T i ⟶ Y)
    (hf : Sieve.ofArrows T f ∈ J Y)

include hf

/-- A universal test descends if the individual tests descend on the covers
obtained by base change. -/
theorem forall_iff_forall_comp_of_local
    (P : ∀ {S : C}, (S ⟶ Y) → Prop)
    (loc : ∀ {S : C} (g : S ⟶ Y),
      Sieve.ofArrows _ (fun i ↦ pullback.fst g (f i)) ∈ J S →
        (∀ i, P (pullback.fst g (f i) ≫ g)) → P g) :
    (∀ {S : C} (g : S ⟶ Y), P g) ↔ ∀ i {Z : C} (b : Z ⟶ T i), P (b ≫ f i) := by
  refine ⟨fun h i Z b ↦ h _, fun h S g ↦ loc g ?_ ?_⟩
  · rw [Sieve.ofArrows_eq_pullback_of_isPullback f (fun i ↦ IsPullback.of_hasPullback g (f i))]
    exact J.pullback_stable _ hf
  · intro i
    rw [pullback.condition]
    exact h i _

end CategoryTheory.GrothendieckTopology
