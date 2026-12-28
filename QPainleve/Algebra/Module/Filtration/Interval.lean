/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Grade.Interval
public import Mathlib.Data.Int.Interval
import Mathlib.Order.SuccPred.Int

/-! # Finite intervals of a decreasing filtration with finite grades -/

public section

namespace Submodule

open Module

universe u

variable {R : Type*} [Ring R] {M : Type u} [AddCommGroup M] [Module R M] {F : ℤ → Submodule R M}
    (ha : Antitone F) {l r : ℤ}
    (hf : ∀ i ∈ Finset.Ico l r, Module.Finite R ((F i).Subquotient (F (i + 1))))

include ha hf in
/-- Finite grades give finite intervals, even when the ambient module is infinite. -/
theorem finite_filtrationInterval (h : l ≤ r) :
    Module.Finite R ((F l).Subquotient (F r)) :=
  finite_filtrationInterval_of_steps (R := R) (F := F)
    (fun _ _ _ ↦ ha (by omega)) h fun _ hi hj ↦ hf _ (Finset.mem_Ico.mpr ⟨hi, hj⟩)

include ha hf in
/-- The dimension of a finite interval is the sum of its grade dimensions,
including for an infinite ambient module. -/
theorem finrank_filtrationInterval_eq_sum [StrongRankCondition R] [HasRankNullity.{u} R]
    (h : l ≤ r) :
    finrank R ((F l).Subquotient (F r)) =
      ∑ i ∈ Finset.Ico l r, finrank R ((F i).Subquotient (F (i + 1))) := by
  induction r using Int.inductionOn' (b := l) with
  | pred r hr => omega
  | zero =>
    have : Subsingleton ((F l).Subquotient (F l)) :=
      Quotient.subsingleton_iff.mpr (comap_subtype_self _)
    rw [finrank_eq_zero_of_subsingleton, Finset.Ico_self, Finset.sum_empty]
  | succ r hr ih =>
    have := finite_filtrationInterval ha hf (show l ≤ r + 1 by omega)
    obtain ⟨he, hi, hs⟩ := Subquotient.shortExact_restrictScalars R (ha hr)
      (ha (show r ≤ r + 1 by omega))
    rw [he.finrank_eq_add hi hs,
      ih (fun i hi ↦ hf i (Finset.Ico_subset_Ico_right (by omega) hi)) hr,
      ← Finset.insert_Ico_right_eq_Ico_add_one hr, Finset.sum_insert (by simp)]

include ha hf in
/-- For constant grade dimension, the dimension of an interval is its
length times the common dimension. -/
theorem finrank_filtrationInterval [StrongRankCondition R] [HasRankNullity.{u} R]
    (d : ℕ) (hd : ∀ i ∈ Finset.Ico l r, finrank R ((F i).Subquotient (F (i + 1))) = d)
    (h : l ≤ r) :
    (finrank R ((F l).Subquotient (F r)) : ℤ) = (r - l) * d := by
  rw [finrank_filtrationInterval_eq_sum ha hf h]
  rw [Finset.sum_congr rfl hd, Finset.sum_const, nsmul_eq_mul]
  push_cast
  rw [Int.card_Ico_of_le _ _ h]

end Submodule
