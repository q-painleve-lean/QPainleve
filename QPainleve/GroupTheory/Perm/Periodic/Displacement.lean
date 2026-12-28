/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.Perm.Periodic.Exchange

/-! # The sum of the positions over one period -/

public section

open Function Finset

namespace Equiv.Perm

variable {m : ℤ} {p q : Equiv.Perm ℤ} {R : ℤ → ℤ → Prop}

/-- Equivariance for translation by the period also transports congruences. -/
theorem modEq_apply_iff (hp : Periodic (fun i ↦ p i - i) m) (x y : ℤ) :
    p x ≡ y [ZMOD m] ↔ x ≡ p.symm y [ZMOD m] := by
  have aux {e : Equiv.Perm ℤ} (he : Periodic (fun i ↦ e i - i) m) {a b : ℤ}
      (h : a ≡ b [ZMOD m]) : e a ≡ e b [ZMOD m] := by
    have ht := he.map_add_of_dvd h.dvd a
    rw [add_sub_cancel] at ht
    rw [ht]
    exact Int.modEq_iff_dvd.mpr (by rw [add_sub_cancel_left]; exact h.dvd)
  constructor
  · intro h
    simpa using aux (periodic_displacement_symm hp) h
  · intro h
    simpa using aux hp h

private theorem sum_residue (hm : 0 < m) (hp : Periodic (fun i ↦ p i - i) m) (a : ℤ) :
    ∑ i ∈ Ico 0 m, (if p i ≡ a [ZMOD m] then (1 : ℤ) else 0) = 1 := by
  have he : p.symm a % m ∈ Ico 0 m :=
    mem_Ico.mpr ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩
  trans ∑ i ∈ Ico 0 m, if i = p.symm a % m then (1 : ℤ) else 0
  swap
  · simp [he]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_Ico.mp hi
  simp only [modEq_apply_iff hp]
  simp only [Int.ModEq, Int.emod_eq_of_lt hi'.1 hi'.2]

/-- Every periodic exchange preserves the sum of the positions over a
fundamental interval, including exchanges across its boundary. -/
theorem PeriodicExchange.sum_eq (h : PeriodicExchange m R p q)
    (hp : Periodic (fun i ↦ p i - i) m) :
    ∑ i ∈ Ico 0 m, q i = ∑ i ∈ Ico 0 m, p i := by
  obtain ⟨hm, a, rfl, -⟩ := periodicExchange_iff.mp h
  have hpos : 0 < m := by omega
  suffices ∑ i ∈ Ico 0 m, p.trans (periodicSwap hm a) i - ∑ i ∈ Ico 0 m, p i =
      (∑ i ∈ Ico 0 m, if p i ≡ a [ZMOD m] then (1 : ℤ) else 0) -
      ∑ i ∈ Ico 0 m, if p i ≡ a + 1 [ZMOD m] then (1 : ℤ) else 0 by
    rwa [sum_residue hpos hp, sum_residue hpos hp, sub_self, sub_eq_zero] at this
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [trans_apply, periodicSwap_apply]
  have he : p i - 1 ≡ a [ZMOD m] ↔ p i ≡ a + 1 [ZMOD m] := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, show a - (p i - 1) = a + 1 - p i by omega]
  have hn (hx : p i ≡ a [ZMOD m]) (hy : p i ≡ a + 1 [ZMOD m]) : False := by
    exact periodicSwap_not_consecutive hm a (.refl a) (hy.symm.trans hx)
  simp only [he]
  split_ifs <;> first | omega | exact (hn (by assumption) (by assumption)).elim

/-- The final translation is determined by the initial displacement
sum alone, independently of any detours in the sequence. -/
theorem PeriodicExchange.sum_eq_mul_of_chain {l : List (Equiv.Perm ℤ)}
    (h : (p :: l).IsChain (PeriodicExchange m R))
    (hm : 0 < m) (hp : Periodic (fun i ↦ p i - i) m)
    {c : ℤ} (hc : ∀ i, (p :: l).getLast (by simp) i = i + c) :
    ∑ i ∈ Ico 0 m, (p i - i) = m * c := by
  induction l generalizing p with
  | nil =>
    change ∀ i, p i = i + c at hc
    simp only [hc, add_sub_cancel_left, sum_const, nsmul_eq_mul, Int.card_Ico_of_le 0 m hm.le,
      sub_zero]
  | cons q l ih =>
    obtain ⟨he, ht⟩ := List.isChain_cons_cons.mp h
    obtain ⟨hm', a, rfl, -⟩ := periodicExchange_iff.mp he
    rw [sum_sub_distrib, ← he.sum_eq hp, ← sum_sub_distrib]
    exact ih ht (periodic_displacement_swap hp hm' a) hc

end Equiv.Perm
