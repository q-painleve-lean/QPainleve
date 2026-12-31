/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Sites.Sieves.Basic

/-! # Pullback squares for representatives of sieves -/

public section

open CategoryTheory

universe v u

/-- Arrows representing a sieve and its pullback form a cartesian square.
Membership of the representatives ensures that every composite through them
belongs to the corresponding sieve, where factorization is unique. -/
theorem CategoryTheory.Sieve.exists_isPullback {C : Type u} [Category.{v} C] {U V X Y : C}
    (S : Sieve U) (f : V ⟶ U) (i : X ⟶ U) (j : Y ⟶ V)
    (hi : S i) (hj : S.pullback f j)
    (li : ∀ ⦃T⦄ (a : T ⟶ U), S a → ∃! b : T ⟶ X, b ≫ i = a)
    (lj : ∀ ⦃T⦄ (a : T ⟶ V), S.pullback f a → ∃! b : T ⟶ Y, b ≫ j = a) :
    ∃ g : Y ⟶ X, IsPullback j g f i := by
  obtain ⟨g, hg, -⟩ := li (j ≫ f) hj
  refine ⟨g, IsPullback.mk' hg.symm ?_ ?_⟩
  · intro T l l' h _
    exact (lj _ ((S.pullback f).downward_closed hj l)).unique rfl h.symm
  · intro T a b hab
    have ha : S (a ≫ f) := hab.symm ▸ S.downward_closed hi b
    obtain ⟨l, hl, -⟩ := lj a ha
    refine ⟨l, hl, (li _ ha).unique ?_ hab.symm⟩
    rw [Category.assoc, hg, ← Category.assoc, hl]
