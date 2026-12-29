/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Shift.SingleFunctors

/-! # Maps from a single object into a shifted object -/

public section

open CategoryTheory

namespace CategoryTheory.SingleFunctors

variable {D E A : Type*} [Category* D] [Category* E] [AddGroup A] [HasShift E A]
    (S : SingleFunctors D E A)

/-- Maps from an object in degree `i` to an object shifted by `n` vanish exactly when
maps from the same object in degree `n + i` to the unshifted object vanish. -/
theorem subsingleton_hom_shift_iff (M : D) (Y : E) (i n : A) :
    Subsingleton ((S.functor i).obj M ⟶ Y⟦n⟧) ↔
      Subsingleton ((S.functor (n + i)).obj M ⟶ Y) := by
  let e := (S.shiftIso n i (n + i) rfl).app M
  exact e.homFromEquiv.subsingleton_congr.symm.trans
    (shiftEquiv _ n).fullyFaithfulFunctor.homEquiv.subsingleton_congr.symm

end CategoryTheory.SingleFunctors
