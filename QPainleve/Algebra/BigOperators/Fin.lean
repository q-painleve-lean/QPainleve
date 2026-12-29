/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-! # Splitting off the first term of a nonempty suffix -/

public section

namespace Fin

variable {m : ℕ} {M : Type*} [CommMonoid M]

/-- Split the product at a nonfinal index into its first term and the next suffix. -/
@[to_additive /-- Split the sum at a nonfinal index into its first term and the next suffix. -/]
theorem prod_Ici_castSucc (f : Fin (m + 1) → M) (j : Fin m) :
    ∏ k ∈ Finset.Ici j.castSucc, f k = f j.castSucc * ∏ k ∈ Finset.Ici j.succ, f k := by
  have he : Finset.Ioi j.castSucc = Finset.Ici j.succ := by
    ext k
    rw [Finset.mem_Ioi, Finset.mem_Ici]
    exact Iff.rfl
  rw [← Finset.mul_prod_Ioi_eq_prod_Ici, he]

/-- Suffix products recover a sequence from its successive quotients and final term. -/
@[to_additive /-- Suffix sums recover a sequence from its successive differences and final term. -/]
theorem prod_Ici_eq_of_eq_div {m : ℕ} {G : Type*} [CommGroup G]
    {f g : Fin (m + 1) → G} (h : ∀ j : Fin m, f j.castSucc = g j.castSucc / g j.succ)
    (hlast : f (last m) = g (last m)) (i : Fin (m + 1)) :
    ∏ k ∈ Finset.Ici i, f k = g i := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [← Fin.top_eq_last, Finset.Ici_top, Finset.prod_singleton, Fin.top_eq_last, hlast]
  | cast j ih => rw [prod_Ici_castSucc, h, ih, div_mul_cancel]

end Fin
