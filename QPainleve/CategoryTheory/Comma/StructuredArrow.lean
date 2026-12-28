/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Postcomposition of costructured arrows
-/

public noncomputable section

open CategoryTheory

/-- Postcomposition by a mono induces a fully faithful functor on costructured arrows. -/
def CategoryTheory.CostructuredArrow.mapFullyFaithful {C D : Type*} [Category* C] [Category* D]
    {S : C ⥤ D} {T T' : D} (m : T ⟶ T') [Mono m] :
    (CostructuredArrow.map (S := S) m).FullyFaithful where
  preimage {A B} g := CostructuredArrow.homMk g.left ((cancel_mono m).mp (by
    erw [Category.assoc]
    exact CostructuredArrow.w g))
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The arrow lifted through a monomorphism has the original source component. -/
@[simp] theorem CategoryTheory.CostructuredArrow.mapFullyFaithful_preimage_left
    {C D : Type*} [Category* C] [Category* D] {S : C ⥤ D}
    {T T' : D} (m : T ⟶ T') [Mono m] {A B : CostructuredArrow S T}
    (g : (CostructuredArrow.map m).obj A ⟶ (CostructuredArrow.map m).obj B) :
    ((CostructuredArrow.mapFullyFaithful m).preimage g).left = g.left := by rfl
