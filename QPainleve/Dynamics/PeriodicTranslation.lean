/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Set.Function
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Order.Ring.Int

/-!
# Comparing periodic translations through an intertwiner

The best shift bound of a filtered map changes by the difference
of the two translations. Hence a finite best bound is incompatible
with unequal translation rates. The families need not be decreasing.
-/

public section

open Set Function

/-- Iterate a translation of an integer-indexed family of subsets. -/
theorem Set.image_iterate_of_shift {X : Type*} {P : ℤ → Set X} {F : X → X}
    {m : ℕ} {a : ℤ} (h : ∀ i, F^[m] '' P i = P (i + a)) (k : ℕ) (i : ℤ) :
    F^[m * k] '' P i = P (i + k * a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, iterate_add, image_comp, ih, h, Nat.cast_succ,
      add_mul, one_mul, add_assoc]

namespace Function.Semiconj

variable {X Y : Type*} {P : ℤ → Set X} {Q : ℤ → Set Y} {F : X → X} {G : Y → Y}
    {f : X → Y} {m n : ℕ} {a b : ℤ} (hf : Semiconj f F G) (hg : Injective G)
    (hp : ∀ i, F^[m] '' P i = P (i + a)) (hq : ∀ i, G^[n] '' Q i = Q (i + b))

include hf hg hp hq

/-- Compare any inclusion with its translate through a common multiple
of the two periods. Only the receiving operator needs to be injective. -/
theorem image_subset_iff_of_shift (i j : ℤ) :
    f '' P i ⊆ Q j ↔ f '' P (i + n * a) ⊆ Q (j + m * b) := by
  rw [← image_iterate_of_shift hp, ← image_iterate_of_shift hq, Nat.mul_comm n m,
    ← image_comp, (hf.iterate_right (m * n)).comp_eq, image_comp,
    image_subset_image_iff (hg.iterate _)]

/-- A map whose order is invariant under simultaneous translation,
and whose order is attained, forces equality of the two slopes. -/
theorem shift_mul_eq_of_isGreatest
    (ht : ∀ i j, f '' P i ⊆ Q (i + j) ↔ f '' P 0 ⊆ Q j)
    {c : ℤ} (hc : IsGreatest {j : ℤ | f '' P 0 ⊆ Q j} c) :
    (n : ℤ) * a = (m : ℤ) * b := by
  have he (j : ℤ) : f '' P 0 ⊆ Q j ↔ f '' P 0 ⊆ Q (j + m * b - n * a) := by
    rw [hf.image_subset_iff_of_shift hg hp hq 0, zero_add, ← ht (n * a), add_sub_cancel]
  have h₁ := hc.2 ((he c).mp hc.1)
  have h₂ := hc.2 ((he (c + n * a - m * b)).mpr (by
    rw [sub_add_cancel, add_sub_cancel_right]
    exact hc.1))
  omega

end Function.Semiconj
