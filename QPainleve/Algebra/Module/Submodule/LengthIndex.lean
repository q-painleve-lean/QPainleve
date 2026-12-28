/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.LengthIndex
import TauCeti.Algebra.BigOperators.Fin

/-! # Relative length along a finite chain -/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {n : ℕ}
    {F : Fin (n + 1) → Submodule R M}
    (h : ∀ i : Fin n, (F i.castSucc).Commensurable (F i.succ))

include h

/-- Adjacent commensurability propagates from the first stage to every
stage, even for chains which are not monotone. -/
theorem Commensurable.of_succ (j : Fin (n + 1)) : (F 0).Commensurable (F j) := by
  induction j using Fin.induction with
  | zero => exact .refl _
  | succ i ih => exact ih.trans (h i)

/-- The change of relative length is the sum of the signed changes at
each step. The steps need not all point in the same direction. -/
theorem lengthIndex_eq_sum_succ :
    lengthIndex (F (Fin.last n)) (F 0) = ∑ i : Fin n, lengthIndex (F i.succ) (F i.castSucc) := by
  have he (i : Fin n) : lengthIndex (F i.succ) (F i.castSucc) =
      lengthIndex (F i.succ) (F 0) - lengthIndex (F i.castSucc) (F 0) :=
    eq_sub_iff_add_eq.mpr ((h i).symm.lengthIndex_add_lengthIndex
      (Commensurable.of_succ h i.castSucc).symm)
  simp_rw [he]
  rw [Fin.sum_univ_succ_sub_castSucc (fun j ↦ lengthIndex (F j) (F 0)), lengthIndex_self, sub_zero]

end Submodule
