/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.Perm.Periodic.Height
public import QPainleve.GroupTheory.Perm.Periodic.Sorting
public import QPainleve.GroupTheory.Perm.Periodic.Intermediate
public import QPainleve.GroupTheory.Perm.Periodic.Displacement
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Moving the cuts of a periodic flag

Use the new positions as labels, so the inverse height shift gives the
initial numbering. A cut can impose any collection of pairwise order
constraints on the old positions. This allows different collections
on different fibres, with no periodicity assumed for the constraints.
-/

public section

open Function Finset

namespace Equiv.Perm

variable {m : ℤ} {h : ℤ → ℤ} (hh : Periodic h m)
    {l : List (Equiv.Perm ℤ)} {R : ℤ → ℤ → Prop}

/-- Sorting after a height shift leaves a uniform translation by the
negative sum of the shifts over one period. The sum is unweighted,
since each label occupies one position regardless of its rank. -/
theorem getLast_heightShift (hm : 0 < m)
    (hl : ((heightShift hh).symm :: l).IsChain (PeriodicExchange m R))
    (hs : StrictMono (((heightShift hh).symm :: l).getLast (by simp))) (i : ℤ) :
    ((heightShift hh).symm :: l).getLast (by simp) i = i - ∑ r ∈ Ico 0 m, h r := by
  have he := eq_add_of_strictMono_int hs
  have ht := PeriodicExchange.sum_eq_mul_of_chain hl hm
    (periodic_displacement_symm (periodic_displacement_heightShift hh)) he
  simp only [heightShift_symm_apply,
    show ∀ a b : ℤ, a - b - a = -b from fun a b ↦ by omega,
    sum_neg_distrib, ← sum_mul] at ht
  rw [he, sub_eq_add_neg]
  congr 1
  apply mul_left_cancel₀ hm.ne'
  rw [mul_neg, ← ht, mul_comm m]

/-- Every reduced sorting sequence preserves an initially ordered
pair throughout if and only if the final heights respect the pair.
Apply this to each pair of labels on opposite sides of a prescribed cut. -/
theorem heightShift_lt_iff_forall_mem
    (hl : ((heightShift hh).symm :: l).IsChain (PeriodicExchange m (· < ·)))
    (hs : StrictMono (((heightShift hh).symm :: l).getLast (by simp)))
    {x y : ℤ} (hxy : x < y) :
    heightShift hh x < heightShift hh y ↔
      ∀ p ∈ (heightShift hh).symm :: l, p (heightShift hh x) < p (heightShift hh y) := by
  constructor
  · intro ht p hp
    exact PeriodicExchange.lt_of_mem hl hp
      (by simpa only [symm_apply_apply] using hxy) ht.not_gt
  · intro ht
    exact hs.lt_iff_lt.mp (ht _ (List.getLast_mem (by simp)))

/-- A single shortest sequence transports the new height order.
It is independent of the cuts to be tested. The last numbering
records the offset needed to read the new cuts. -/
theorem exists_heightShift_chain (hm : 0 < m) :
    ∃ l : List (Equiv.Perm ℤ),
      l.length = (periodicInversions m (heightShift hh).symm).ncard ∧
      ((heightShift hh).symm :: l).IsChain (PeriodicExchange m (· < ·)) ∧
      ∀ i, ((heightShift hh).symm :: l).getLast (by simp) i = i - ∑ r ∈ Ico 0 m, h r := by
  have hp := periodic_displacement_symm (periodic_displacement_heightShift hh)
  obtain ⟨l, hn, hl, c, hc⟩ :=
    exists_periodicExchange_chain (R := (· < ·)) hm hp fun _ _ h _ ↦ h
  have he := hl.imp (S := PeriodicExchange m (· < ·)) fun _ _ e ↦ e.mono fun _ _ ↦ And.left
  refine ⟨l, hn, he, getLast_heightShift hh hm he ?_⟩
  intro x y hxy
  rw [hc, hc]
  exact add_lt_add_left hxy _

end Equiv.Perm
