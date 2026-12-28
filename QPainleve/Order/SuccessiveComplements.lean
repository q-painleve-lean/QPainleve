/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Order.Lattice.Nat
import TauCeti.Order.SupIndep

/-! # Independence of successive complements in a chain -/

public section

variable {L : Type*} [CompleteLattice L] [IsModularLattice L] [IsCompactlyGenerated L]

/-- A linearly ordered family is independent if each member is
disjoint from the supremum of its predecessors. -/
theorem iSupIndep_of_disjoint_predecessors {ι : Type*} [LinearOrder ι] {G : ι → L}
    (h : ∀ i, Disjoint (G i) (⨆ j < i, G j)) : iSupIndep G := by
  refine iSupIndep_iff_supIndep.mpr fun s ↦ iSupIndep_comp_coe_iff_supIndep.mp ?_
  refine TauCeti.iSupIndep_of_disjoint_biSup_rank_le (fun i : s ↦ OrderDual.toDual i.val)
    fun i ↦ (h i).mono_right ?_
  refine iSup_le fun j ↦ iSup_le fun hj ↦ le_iSup_of_le j.val (le_iSup_of_le ?_ le_rfl)
  exact lt_of_le_of_ne (show j.val ≤ i.val from hj.2) (fun he ↦ hj.1 (Subtype.ext he))

omit [IsCompactlyGenerated L] [IsModularLattice L] in
/-- Each stage is the starting stage and the preceding increments. -/
theorem eq_sup_iSup_lt_of_succ_eq_sup {P G : ℕ → L}
    (hs : ∀ n, P (n + 1) = P n ⊔ G n) (n : ℕ) :
    P n = P 0 ⊔ ⨆ j < n, G j := by
  induction n with
  | zero => simp
  | succ n ih => rw [hs, ih, Nat.iSup_lt_succ, sup_assoc]

/-- Successive relative complements in a chain form an independent family. -/
theorem iSupIndep_of_succ_eq_sup {P G : ℕ → L}
    (hs : ∀ n, P (n + 1) = P n ⊔ G n) (hd : ∀ n, Disjoint (P n) (G n)) :
    iSupIndep G := by
  refine iSupIndep_of_disjoint_predecessors fun i ↦ (hd i).symm.mono_right ?_
  rw [eq_sup_iSup_lt_of_succ_eq_sup hs i]
  exact le_sup_right
