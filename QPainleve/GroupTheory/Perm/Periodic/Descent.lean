/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.AddConstMap.Equiv
import Mathlib.Order.SuccPred.Int

/-! # Adjacent descents and translations of the integer line -/

public section

open Function

open scoped AddConstMap

namespace Equiv.Perm

variable {p : Perm ℤ}

/-- An increasing bijection of the integers is a translation. -/
theorem eq_add_of_strictMono_int (h : StrictMono p) (x : ℤ) : p x = x + p 0 := by
  let e : ℤ ≃o ℤ := { p with map_rel_iff' := h.le_iff_le }
  let g : AddConstMap ℤ ℤ 1 1 := ⟨p, fun i ↦ e.map_succ i⟩
  simpa only [Int.cast_id, zero_add, add_comm x] using! AddConstMapClass.map_add_int g 0 x

/-- If the order has changed, some inverted pair occupies consecutive
positions in the new numbering. -/
theorem exists_adjacent_descent (h : ¬ StrictMono p) :
    ∃ x y, x < y ∧ p x = p y + 1 := by
  by_contra! hn
  have hs : StrictMono p.symm := by
    refine strictMono_int_of_lt_succ fun i ↦ ?_
    have he := p.symm.injective.ne (show i ≠ i + 1 by omega)
    exact lt_of_le_of_ne (le_of_not_gt fun hlt ↦
      hn _ _ hlt (by rw [apply_symm_apply, apply_symm_apply])) he
  exact h fun _ _ hlt ↦ hs.lt_iff_lt.mp (by simpa using hlt)

end Equiv.Perm

namespace AddConstEquiv

variable {m : ℤ} {p : ℤ ≃+c[m, m] ℤ}

/-- A positive period supporting a descent is at least two. -/
theorem one_lt_of_not_strictMono (hm : 0 < m)
    (h : ¬ StrictMono p) : 1 < m := by
  by_contra! hle
  obtain rfl : m = 1 := by omega
  apply h
  exact strictMono_int_of_lt_succ fun i ↦ by
    rw [AddConstMapClass.map_add_const]
    omega

end AddConstEquiv
