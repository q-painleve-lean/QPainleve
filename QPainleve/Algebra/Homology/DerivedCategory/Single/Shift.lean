/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! # Maps from a single object into a shifted complex -/

public section

open CategoryTheory

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Maps from an object in degree `i` to a complex shifted by `n` vanish exactly when
maps from the same object in degree `n + i` to the unshifted complex vanish. -/
theorem subsingleton_hom_singleFunctor_shift_iff (M : C) (Y : DerivedCategory C) (i n : ℤ) :
    Subsingleton ((singleFunctor C i).obj M ⟶ Y⟦n⟧) ↔
      Subsingleton ((singleFunctor C (n + i)).obj M ⟶ Y) := by
  let e := ((singleFunctors C).shiftIso n i (n + i) rfl).app M
  exact e.homFromEquiv.subsingleton_congr.symm.trans
    (shiftEquiv _ n).fullyFaithfulFunctor.homEquiv.subsingleton_congr.symm

end DerivedCategory
