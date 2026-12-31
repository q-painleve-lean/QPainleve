/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.SuccPred.Fin
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Set.Monotone
import TauCeti.Order.Fin.Induction

/-! # Products and sums on finite intervals and suffixes -/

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

/-- Suffix products recover a sequence from a multiplicative recurrence and final term. -/
@[to_additive /-- Suffix sums recover a sequence from an additive recurrence and final term. -/]
theorem prod_Ici_eq_of_mul_eq
    {f g : Fin (m + 1) → M} (h : ∀ j : Fin m, f j.castSucc * g j.succ = g j.castSucc)
    (hlast : f (last m) = g (last m)) (i : Fin (m + 1)) :
    ∏ k ∈ Finset.Ici i, f k = g i := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [← Fin.top_eq_last, Finset.Ici_top, Finset.prod_singleton, Fin.top_eq_last, hlast]
  | cast j ih => rw [prod_Ici_castSucc, ih, h]

/-- For an integer sequence decreasing weakly on a closed interval, the sum of
the natural-number drops on its steps is the drop between its endpoints. -/
theorem sum_Ico_toNat_sub_succ_of_antitoneOn {i j : Fin m} (hij : i ≤ j)
    (f : Fin m → ℤ) (hm : AntitoneOn f (Set.Icc i j)) :
    ∑ a ∈ Finset.Ico i j, (f a - f (Order.succ a)).toNat = (f i - f j).toNat := by
  obtain _ | m := m
  · exact Fin.elim0 i
  induction i, j, hij using Fin.le_induction_castSucc with
  | refl => simp
  | succ i a hia ih =>
    have hlt := a.castSucc_lt_succ
    have he := (Finset.insert_Ico_right_eq_Ico_succ_of_not_isMax hia hlt.not_isMax).symm
    rw [Fin.orderSucc_castSucc] at he
    rw [he, Finset.sum_insert (by simp), Fin.orderSucc_castSucc,
      ih (hm.mono (Set.Icc_subset_Icc_right hlt.le))]
    have h₁ := hm ⟨le_rfl, hia.trans hlt.le⟩ ⟨hia, hlt.le⟩ hia
    have h₂ := hm ⟨hia, hlt.le⟩ ⟨hia.trans hlt.le, le_rfl⟩ hlt.le
    lia

end Fin

open Finset in
/-- A monotone binary tuple of sum `w` consists of zeros followed by `w` ones. -/
theorem Monotone.le_and_eq_ite_of_sum_toNat_eq {n w : ℕ} {e : Fin n → ℤ}
    (he : Monotone e) (h₀ : ∀ i, 0 ≤ e i) (h₁ : ∀ i, e i ≤ 1)
    (hw : (∑ i, e i).toNat = w) :
    w ≤ n ∧ e = fun i ↦ if n ≤ i.val + w then 1 else 0 := by
  have hs : ∑ i, e i = (#{i | e i = 1} : ℤ) := by
    rw [← sum_boole]
    refine sum_congr rfl fun i _ ↦ ?_
    have := h₀ i
    have := h₁ i
    split <;> omega
  rw [hs, Int.toNat_natCast] at hw
  have hc := card_filter_add_card_filter_not (s := univ) (fun j ↦ e j = 1)
  rw [hw, card_univ, Fintype.card_fin] at hc
  refine ⟨by omega, ?_⟩
  funext i
  have hi := Fin.lt_card_filter_univ_iff_apply_of_imp (j := i) (fun j ↦ ¬ e j = 1)
    (fun j k h hj hk ↦ hj (le_antisymm (h₁ j) (hk ▸ he h)))
  have := h₀ i
  have := h₁ i
  split <;> omega
