/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Object properties and groupoid fibers of full subpseudofunctors -/

public section

namespace CategoryTheory.Pseudofunctor.ObjectProperty

variable {B : Type*} [Bicategory B] {F : Pseudofunctor B Cat} {P Q : F.ObjectProperty}

@[ext] theorem ext (e : ∀ i M, P.prop i M ↔ Q.prop i M) : P = Q := by
  cases P
  cases Q
  congr
  exact funext fun i ↦ funext fun M ↦ propext (e i M)

variable (P) [P.IsClosedUnderMapObj]

/-- Restricting the objects in a groupoid fiber preserves invertibility of arrows. -/
instance (i : B) [IsGroupoid (F.obj i)] : IsGroupoid (P.fullsubcategory.obj i) :=
  inferInstanceAs (IsGroupoid (P.prop i).FullSubcategory)

end CategoryTheory.Pseudofunctor.ObjectProperty
