/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
public import TauCeti.Data.ZMod.FinEquiv
public import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Data.ZMod.Basic
import TauCeti.Data.ZMod.Induction
import Mathlib.Logic.Embedding.Set
import Mathlib.Data.Fintype.Lattice

/-!
# Order of representatives of a cyclic map

A map of finite cycles that increases by one at exactly one source edge per
target edge has its selected representatives in order when cut at a preimage
of zero.
-/

public section

namespace ZMod

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- Some maximum of a nonconstant cyclic sequence immediately precedes a drop. -/
theorem exists_max_succ_lt {α : Type*} [LinearOrder α] (w : ZMod n → α)
    (hne : ∃ i j, w i ≠ w j) :
    ∃ k, (∀ i, w i ≤ w k) ∧ w (k + 1) < w k := by
  let A := {i | ∀ j, w j ≤ w i}
  have hA : A.Nonempty := Finite.exists_max w
  have hn : A ≠ Set.univ := by
    intro he
    have hc (i : ZMod n) : ∀ j, w j ≤ w i := show i ∈ A from he.symm ▸ Set.mem_univ i
    obtain ⟨i, j, hij⟩ := hne
    exact hij (le_antisymm (hc j i) (hc i j))
  obtain ⟨k, hk, hnext⟩ := ZMod.exists_mem_add_one_notMem hA hn
  have hmax : ∀ i, w i ≤ w k := hk
  have hlt : w (k + 1) < w k :=
    lt_of_not_ge fun he ↦ hnext fun i ↦ le_trans (hmax i) he
  exact ⟨k, hmax, hlt⟩

/-- Suppose a map of cycles increases by one precisely at the edges in the image
of `retain` and is constant at the remaining edges. Then a chosen section
`survive` lists the representatives in strictly increasing order after rotating
the source to start at `survive 0`. -/
theorem strictMono_val_sub_of_succ_eq_add_ite
    (survive : ZMod n → ZMod m) (retain : ZMod n ↪ ZMod m) (a : ZMod m → ZMod n)
    (ha : ∀ j, a (survive j) = j)
    (hstep : ∀ j, a (j + 1) = a j + if j ∈ Set.range retain then (1 : ZMod n) else 0) :
    StrictMono fun j : Fin n ↦ (survive (ZMod.finEquiv n j) - survive 0).val := by
  classical
  let o := survive 0
  let steps := Finset.univ.image (fun j ↦ (retain j - o).val)
  let count (t : ℕ) := ∑ s ∈ Finset.range t, if s ∈ steps then (1 : ℕ) else 0
  have hc : steps.card = n := by
    rw [Finset.card_image_of_injective]
    · exact ZMod.card n
    · exact (ZMod.val_injective m).comp ((Equiv.subRight o).injective.comp retain.injective)
  have hmono : Monotone count := monotone_nat_of_le_succ fun t ↦ by
    dsimp only [count]
    rw [Finset.sum_range_succ]
    exact Nat.le_add_right _ _
  have hbound (t : ℕ) : count t ≤ n := by
    dsimp only [count]
    rw [Finset.sum_boole, ← hc]
    exact Finset.card_le_card fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hstep' {t : ℕ} (ht : t < m) : t ∈ steps ↔ o + (t : ZMod m) ∈ Set.range retain := by
    simp only [steps, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    exact exists_congr fun j ↦ by
      have htval : (t : ZMod m).val = t := ZMod.val_natCast_of_lt ht
      conv_lhs => rw [← htval, (ZMod.val_injective m).eq_iff]
      rw [sub_eq_iff_eq_add, add_comm (t : ZMod m)]
  have hcount (t : ℕ) (ht : t ≤ m) : a (o + (t : ZMod m)) = (count t : ZMod n) := by
    induction t with
    | zero => simpa [count, o] using ha 0
    | succ t ih =>
      rw [Nat.cast_succ, ← add_assoc, hstep, ih (by omega)]
      dsimp only [count]
      rw [Finset.sum_range_succ, Nat.cast_add]
      simp only [← hstep' (t := t) (by omega)]
      split <;> simp
  have hval (j : ZMod n) : count (survive j - o).val = j.val := by
    by_cases hj : j = 0
    · simp [hj, o, count]
    have hcast : (count (survive j - o).val : ZMod n) = j := by
      rw [← hcount _ (ZMod.val_lt _).le, ZMod.natCast_zmod_val, add_sub_cancel, ha]
    have hlt := hbound (survive j - o).val
    rcases hlt.lt_or_eq with hlt | hEq
    · exact (ZMod.val_natCast_of_lt hlt).symm.trans (congrArg ZMod.val hcast)
    · rw [hEq, ZMod.natCast_self] at hcast
      exact (hj hcast.symm).elim
  intro j l hjl
  refine lt_of_not_ge fun h ↦ ?_
  have hle := hmono h
  rw [hval, hval] at hle
  have hvalFin (j : Fin n) : (ZMod.finEquiv n j).val = j.val := by
    rw [ZMod.finEquiv_apply, ZMod.val_natCast_of_lt j.isLt]
  simp only [hvalFin] at hle
  exact (not_le_of_gt hjl) hle

open TauCeti

/-- Enumerate the surviving indices in cyclic order, starting just after `t`.
This uses `Fin.succAbove` through Tau Ceti's `finSuccAboveEquiv`. -/
def survivingIndices {n : ℕ} [NeZero n] (t : ZMod (n + 1)) :
    ZMod n ≃ {j : ZMod (n + 1) // j ≠ t} :=
  (ZMod.finEquiv n).symm.toEquiv.trans <|
    (finSuccAboveEquiv (Fin.last n)).trans <|
      ((ZMod.finEquiv (n + 1)).toEquiv.trans (Equiv.addRight (t + 1))).subtypeEquiv (by
        intro j
        have hsum : (n : ZMod (n + 1)) + 1 = 0 := by
          exact_mod_cast ZMod.natCast_self (n + 1)
        have hlast : (ZMod.finEquiv (n + 1)) (Fin.last n) + (t + 1) = t := by
          rw [ZMod.finEquiv_apply, Fin.val_last, add_left_comm, hsum, add_zero]
        let e := (ZMod.finEquiv (n + 1)).toEquiv.trans (Equiv.addRight (t + 1))
        have he : e (Fin.last n) = t := hlast
        exact not_congr (e.injective.eq_iff.symm.trans (by rw [he])))

/-- Integer representatives in the deletion numbering. -/
theorem survivingIndices_val {n : ℕ} [NeZero n] (t : ZMod (n + 1)) (j : ZMod n) :
    (survivingIndices t j).val = (j.val : ZMod (n + 1)) + (t + 1) := by
  simp [survivingIndices, add_assoc]

/-- Read the predecessor at the seam in the old numbering. -/
theorem survivingIndices_succ_sub_one {n : ℕ} [NeZero n]
    (t : ZMod (n + 1)) (j : ZMod n) :
    (survivingIndices t (j + 1)).val - 1 =
      if j.val + 1 = n then t else (survivingIndices t j).val := by
  have hj := ZMod.val_lt j
  have hcast : j + 1 = ((j.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [hcast]
  by_cases h : j.val + 1 = n
  · rw [ite_eq_left h, survivingIndices_val, h, ZMod.natCast_self, ZMod.val_zero, Nat.cast_zero,
      zero_add, add_sub_cancel_right]
  · rw [ite_eq_right h, survivingIndices_val, ZMod.val_natCast_of_lt (by omega),
      survivingIndices_val, Nat.cast_succ]
    ring

/-- The final survivor is immediately before the removed position. -/
theorem survivingIndices_eq_pred_of_last {n : ℕ} [NeZero n] (t : ZMod (n + 1))
    (j : ZMod n) (hj : j.val + 1 = n) :
    (survivingIndices t j).val = t - 1 := by
  have h : (j.val : ZMod (n + 1)) + 1 + 1 = 0 := by
    have hh : j.val + 1 + 1 = n + 1 := by omega
    have hh' : ((j.val + 1 + 1 : ℕ) : ZMod (n + 1)) = 0 := by rw [hh, ZMod.natCast_self]
    simpa only [Nat.cast_add, Nat.cast_one] using hh'
  rw [survivingIndices_val]
  rw [eq_sub_iff_add_eq]
  calc
    _ = (j.val : ZMod (n + 1)) + 1 + 1 + t := by ac_rfl
    _ = t := by rw [h, zero_add]

/-- The surviving successor skips over the deleted position exactly once. -/
theorem skip_next (t : ZMod (n + 1)) (j : ZMod n) :
    (survivingIndices t).asEmbedding (j + 1) =
      if (survivingIndices t).asEmbedding j + 1 = t then t + 1
      else (survivingIndices t).asEmbedding j + 1 := by
  have he := survivingIndices_succ_sub_one t j
  rw [Equiv.asEmbedding_apply, Equiv.asEmbedding_apply]
  by_cases hj : j.val + 1 = n
  · rw [ite_eq_left hj] at he
    rw [survivingIndices_eq_pred_of_last t j hj, sub_add_cancel, ite_eq_left rfl,
      sub_eq_iff_eq_add.mp he]
  · have hh : (survivingIndices t j).val + 1 ≠ t := by
      intro hh
      rw [ite_eq_right hj, sub_eq_iff_eq_add, hh] at he
      exact (survivingIndices t _).property he
    rw [ite_eq_right hh]
    rw [ite_eq_right hj] at he
    exact sub_eq_iff_eq_add.mp he

/-- Count a successor incidence either directly or along the path through the deleted index. -/
theorem skip_incidence {R : Type*} [MulZeroOneClass R] [Add R]
    [Std.LawfulIdentity (· + ·) (0 : R)] (k : ZMod (n + 1)) (i j : ZMod n) :
    (if (survivingIndices k).asEmbedding j = (survivingIndices k).asEmbedding i + 1 then
        (1 : R) else 0) +
      (if k = (survivingIndices k).asEmbedding i + 1 then (1 : R) else 0) *
        (if (survivingIndices k).asEmbedding j = k + 1 then (1 : R) else 0) =
          if j = i + 1 then 1 else 0 := by
  simp only [← (survivingIndices k).asEmbedding.injective.eq_iff (a := j) (b := i + 1), skip_next]
  by_cases h : (survivingIndices k).asEmbedding i + 1 = k
  · have hj : (survivingIndices k).asEmbedding j ≠ k := (survivingIndices k j).property
    simp only [h, hj, ite_true, ite_false, Std.LawfulLeftIdentity.left_id]
  · simp only [h, Ne.symm h, ite_false, zero_mul, Std.LawfulRightIdentity.right_id]

/-- Cyclically ordered labels remain cyclically ordered after a deletion embedding. -/
theorem strictMono_val_sub_skip {α : Type*} [Preorder α] (t : ZMod (n + 1))
    (f : α → ZMod n) (c : ZMod n) (hf : StrictMono fun j ↦ (f j - c).val) :
    StrictMono fun j ↦
      ((survivingIndices t).asEmbedding (f j) - (survivingIndices t).asEmbedding c).val := by
  intro i j hij
  have hh := hf hij
  have hi := (f i).val_lt
  have hj := (f j).val_lt
  have h₀ := c.val_lt
  simp only [Equiv.asEmbedding_apply, survivingIndices_val, add_sub_add_right_eq_sub,
    ZMod.val_sub_eq_ite, ZMod.val_natCast_of_lt (by omega : (f i).val < n + 1),
    ZMod.val_natCast_of_lt (by omega : (f j).val < n + 1),
    ZMod.val_natCast_of_lt (by omega : c.val < n + 1)] at *
  split_ifs at hh ⊢ <;> omega

end ZMod
