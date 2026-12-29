/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin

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
  rw [Finset.Ici_eq_cons_Ioi, Finset.prod_cons, he]

end Fin
