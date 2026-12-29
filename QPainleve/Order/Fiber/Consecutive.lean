/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Data.Finset.Sort
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Crossing

/-!
# Consecutive occurrences of a value

Starting at an index `a`, list the indices where `J` takes the value `J a` in increasing order.
The gaps between consecutive entries and the interval after the last entry contain no further
occurrences.
-/

public section

namespace OrderEmbedding

variable {ι α : Type*} [LinearOrder ι] {m : ℕ}

/-- An increasing list starting at `a` gives consecutive occurrences of `J a` through the
last occurrence exactly when its range is the fiber of `J a` restricted to `Set.Ici a`. -/
theorem fiber_Ici_iff_mem_range (J : ι → α) (a : ι) (σ : Fin (m + 1) ↪o ι) :
    (σ 0 = a ∧ (∀ j, J (σ j) = J a) ∧
      (∀ j : Fin m, ∀ b, σ j.castSucc < b → b < σ j.succ → J b ≠ J a) ∧
      (∀ b, σ (Fin.last m) < b → J b ≠ J a)) ↔
    σ 0 = a ∧ ∀ b, b ∈ Set.range σ ↔ a ≤ b ∧ J b = J a := by
  refine and_congr_right fun h₀ ↦ ?_
  have hmin (j) : a ≤ σ j := h₀ ▸ σ.monotone (Fin.zero_le j)
  constructor
  · rintro ⟨hJ, hgap, hlast⟩ b
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨hmin j, hJ j⟩
    · rintro ⟨hab, hb⟩
      rcases lt_trichotomy b (σ (Fin.last m)) with h | h | h
      · obtain ⟨j, hj, hj'⟩ := Fin.exists_castSucc_le_and_lt_succ σ (h₀.le.trans hab) h
        exact ⟨j.castSucc, hj.eq_of_not_lt fun hlt ↦ hgap j b hlt hj' hb⟩
      · exact ⟨_, h.symm⟩
      · exact (hlast b h hb).elim
  · intro hr
    refine ⟨fun j ↦ ((hr _).mp ⟨j, rfl⟩).2, ?_, ?_⟩
    · intro j b h₁ h₂ hb
      obtain ⟨k, rfl⟩ := (hr b).mpr ⟨(hmin _).trans h₁.le, hb⟩
      exact (σ.lt_iff_lt.mp h₂).not_ge (Fin.castSucc_lt_iff_succ_le.mp (σ.lt_iff_lt.mp h₁))
    · intro b h hb
      obtain ⟨k, rfl⟩ := (hr b).mpr ⟨(hmin _).trans h.le, hb⟩
      exact h.not_ge (σ.monotone (Fin.le_last k))

/-- An increasing list of finite indices covers the whole suffix if and
only if it advances by one at every step and ends at the final index. -/
theorem range_eq_Ici_iff {n : ℕ} (σ : Fin (m + 1) ↪o Fin (n + 1)) :
    Set.range σ = Set.Ici (σ 0) ↔
      (∀ j : Fin m, (σ j.castSucc).val + 1 = (σ j.succ).val) ∧
        σ (Fin.last m) = Fin.last n := by
  have H := σ.fiber_Ici_iff_mem_range (fun _ ↦ ()) (σ 0)
  simp only [true_and, eq_self, ne_eq, not_true_eq_false, and_true, forall_const] at H
  rw [Set.ext_iff]
  change (∀ b, b ∈ Set.range σ ↔ σ 0 ≤ b) ↔ _
  rw [← H]
  constructor
  · rintro ⟨hg, hl⟩
    constructor
    · intro j
      exact Fin.val_add_one_eq_of_covBy ⟨σ.strictMono j.castSucc_lt_succ, fun {b} ↦ hg j b⟩
    · exact le_antisymm (Fin.le_last _) (le_of_not_gt (hl _))
  · rintro ⟨hg, hl⟩
    constructor
    · intro j b h₁ h₂
      exact (Fin.covBy_of_val_add_one_eq (hg j)).2 h₁ h₂
    · intro b h
      rw [hl] at h
      exact h.not_ge (Fin.le_last _)

end OrderEmbedding

namespace QPainleve

/-- In a finite linear order one can list all occurrences of `J a` from `a` onwards,
with no further occurrences between consecutive entries or after the last entry. -/
theorem exists_orderEmbedding_fiber_Ici {ι α : Type*} [LinearOrder ι] [Finite ι]
    (J : ι → α) (a : ι) :
    ∃ (m : ℕ) (σ : Fin (m + 1) ↪o ι), σ 0 = a ∧ (∀ j, J (σ j) = J a) ∧
      (∀ j : Fin m, ∀ b, σ j.castSucc < b → b < σ j.succ → J b ≠ J a) ∧
      (∀ b, σ (Fin.last m) < b → J b ≠ J a) := by
  classical
  let := Fintype.ofFinite ι
  let s := Finset.univ.filter fun b ↦ a ≤ b ∧ J b = J a
  have ha : a ∈ s := by simp [s]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨a, ha⟩).ne'
  let σ := s.orderEmbOfFin hm
  have hr (b) : b ∈ Set.range σ ↔ a ≤ b ∧ J b = J a := by
    rw [Finset.range_orderEmbOfFin]
    simp [s]
  obtain ⟨j, hj⟩ := (hr a).mpr ⟨le_rfl, rfl⟩
  refine ⟨m, σ, (σ.fiber_Ici_iff_mem_range J a).mpr ⟨?_, hr⟩⟩
  exact le_antisymm ((σ.monotone (Fin.zero_le j)).trans hj.le) ((hr _).mp ⟨0, rfl⟩).1

end QPainleve
