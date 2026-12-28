/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.Perm.Periodic.Crossing
import Mathlib.Order.SuccPred.Int

/-! # Adjacent descents and translations of the integer line -/

public section

open Function

namespace Equiv.Perm

variable {p : Equiv.Perm ℤ} {m : ℤ}

/-- An increasing bijection of the integers is a translation. -/
theorem eq_add_of_strictMono_int (h : StrictMono p) (x : ℤ) : p x = x + p 0 := by
  let e : ℤ ≃o ℤ := { p with map_rel_iff' := h.le_iff_le }
  have he : Periodic (fun i ↦ p i - i) 1 := periodic_displacement_iff.mpr fun i ↦
    e.map_succ i
  have hh := he.map_add_of_dvd (one_dvd x) 0
  rwa [zero_add, add_comm (p 0)] at hh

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

/-- A positive period supporting a descent is at least two. -/
theorem one_lt_of_not_strictMono (hm : 0 < m) (hp : Periodic (fun i ↦ p i - i) m)
    (h : ¬ StrictMono p) : 1 < m := by
  by_contra! hle
  obtain rfl : m = 1 := by omega
  apply h
  exact strictMono_int_of_lt_succ fun i ↦ by
    rw [periodic_displacement_iff.mp hp]
    omega

end Equiv.Perm
