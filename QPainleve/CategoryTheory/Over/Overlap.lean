/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-! # Overlap projections for families in a slice category -/

public noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] {J : Type*}

/-- Lift both projections of a test square to the slice over the base,
using their common composite as structure morphism. -/
abbrev sliceOverlap {B : C} {Y : Over B} {T : J → Over B}
    (f : ∀ i, T i ⟶ Y) {X : C} {i j : J}
    {p : X ⟶ (T i).left} {q : X ⟶ (T j).left}
    (s : CommSq p q (f i).left (f j).left) :
    let U := Over.mk ((p ≫ (f i).left) ≫ Y.hom)
    {t : (U ⟶ T i) × (U ⟶ T j) // t.2 ≫ f j = t.1 ≫ f i} :=
  ⟨⟨Over.homMk p (by simp), Over.homMk q (by
    change q ≫ (T j).hom = (p ≫ (f i).left) ≫ Y.hom
    rw [s.w, Category.assoc, Over.w])⟩, Over.OverMorphism.ext s.w.symm⟩

/-- The projections of a pairwise overlap of the covering family, as slice arrows. -/
abbrev coverOverlap {B : C} {Y : Over B} {T : J → Over B}
    (f : ∀ i, T i ⟶ Y) (i j : J) [HasPullback (f i).left (f j).left] :=
  sliceOverlap f (i := i) (j := j) (IsPullback.of_hasPullback (f i).left (f j).left).toCommSq

end CategoryTheory.Over
