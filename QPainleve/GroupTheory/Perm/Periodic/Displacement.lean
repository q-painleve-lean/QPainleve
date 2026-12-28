/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.Perm.Periodic.Exchange
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Int.Interval
import QPainleve.Algebra.AddConstMap.Int

/-! # The sum of the positions over one period -/

public section

open Finset

open scoped AddConstMap

namespace AddConstEquiv

variable {m : ℤ} {p q : ℤ ≃+c[m, m] ℤ} {R : ℤ → ℤ → Prop}

private theorem sum_residue (hm : 0 < m) (p : ℤ ≃+c[m, m] ℤ) (a : ℤ) :
    ∑ i ∈ Ico 0 m, (if p i ≡ a [ZMOD m] then (1 : ℤ) else 0) = 1 := by
  have he : p.symm a % m ∈ Ico 0 m :=
    mem_Ico.mpr ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩
  trans ∑ i ∈ Ico 0 m, if i = p.symm a % m then (1 : ℤ) else 0
  swap
  · simp [he]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_Ico.mp hi
  simp only [modEq_apply_iff p]
  simp only [Int.ModEq, Int.emod_eq_of_lt hi'.1 hi'.2]

/-- Every periodic exchange preserves the sum of the positions over a
fundamental interval, including exchanges across its boundary. -/
theorem PeriodicExchange.sum_eq (h : PeriodicExchange m R p q) :
    ∑ i ∈ Ico 0 m, q i = ∑ i ∈ Ico 0 m, p i := by
  obtain ⟨hm, a, rfl, -⟩ := periodicExchange_iff.mp h
  have hpos : 0 < m := by omega
  suffices ∑ i ∈ Ico 0 m, p.trans (periodicSwap hm a) i - ∑ i ∈ Ico 0 m, p i =
      (∑ i ∈ Ico 0 m, if p i ≡ a [ZMOD m] then (1 : ℤ) else 0) -
      ∑ i ∈ Ico 0 m, if p i ≡ a + 1 [ZMOD m] then (1 : ℤ) else 0 by
    rwa [sum_residue hpos p, sum_residue hpos p, sub_self, sub_eq_zero] at this
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [trans_apply, periodicSwap_apply]
  have he : p i - 1 ≡ a [ZMOD m] ↔ p i ≡ a + 1 [ZMOD m] := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, show a - (p i - 1) = a + 1 - p i by omega]
  have hn (hx : p i ≡ a [ZMOD m]) (hy : p i ≡ a + 1 [ZMOD m]) : False := by
    exact periodicSwap_not_consecutive hm a (.refl a) (hy.symm.trans hx)
  simp only [he]
  split_ifs <;> first | omega | exact (hn (by assumption) (by assumption)).elim

/-- The sum over one period is invariant along every exchange
sequence, including partial sequences and those containing detours. -/
theorem PeriodicExchange.sum_eq_of_chain {l : List (ℤ ≃+c[m, m] ℤ)}
    (h : (p :: l).IsChain (PeriodicExchange m R)) :
    ∑ i ∈ Ico 0 m, (p :: l).getLast (by simp) i = ∑ i ∈ Ico 0 m, p i :=
  h.induction (fun q ↦ ∑ i ∈ Ico 0 m, q i = ∑ i ∈ Ico 0 m, p i) _
    (fun _ _ he hh ↦ he.sum_eq.trans hh) (fun _ ↦ rfl) _ (List.getLast_mem (by simp))

/-- The final translation is determined by the initial displacement
sum alone, independently of any detours in the sequence. -/
theorem PeriodicExchange.sum_eq_mul_of_chain {l : List (ℤ ≃+c[m, m] ℤ)}
    (h : (p :: l).IsChain (PeriodicExchange m R)) (hm : 0 ≤ m)
    {c : ℤ} (hc : ∀ i, (p :: l).getLast (by simp) i = i + c) :
    ∑ i ∈ Ico 0 m, (p i - i) = m * c := by
  rw [sum_sub_distrib, ← sum_eq_of_chain h, ← sum_sub_distrib]
  simp only [hc, add_sub_cancel_left, sum_const, nsmul_eq_mul, Int.card_Ico_of_le 0 m hm, sub_zero]

end AddConstEquiv
