/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Shift.Basic

/-! # Vanishing of maps into a twice shifted object -/

public section

namespace CategoryTheory

/-- A shift by a sum and the corresponding successive shifts give equivalent
vanishing conditions on maps from any source. -/
theorem subsingleton_hom_shift_shift_iff {C A : Type*} [Category* C] [AddMonoid A]
    [HasShift C A] {X Y : C} {i j : A} :
    Subsingleton (X ⟶ Y⟦i⟧⟦j⟧) ↔ Subsingleton (X ⟶ Y⟦i + j⟧) :=
  ((shiftFunctorAdd C i j).app Y).homToEquiv.subsingleton_congr.symm

end CategoryTheory
