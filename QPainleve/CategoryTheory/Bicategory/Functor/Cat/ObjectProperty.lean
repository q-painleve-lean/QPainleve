/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Groupoid fibers of full subpseudofunctors -/

public section

namespace CategoryTheory.Pseudofunctor.ObjectProperty

variable {B : Type*} [Bicategory B] {F : Pseudofunctor B Cat} (P : F.ObjectProperty)
    [P.IsClosedUnderMapObj]

/-- Restricting the objects in a groupoid fiber preserves invertibility of arrows. -/
instance (i : B) [IsGroupoid (F.obj i)] : IsGroupoid (P.fullsubcategory.obj i) :=
  inferInstanceAs (IsGroupoid (P.prop i).FullSubcategory)

end CategoryTheory.Pseudofunctor.ObjectProperty
