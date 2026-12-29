/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Ring.NegOnePow

/-! # Alternating sums of sequences with an odd shift -/

public section

/-- An odd shift changes the sign of a summand in the alternating sum.
For natural-valued summands it suffices to know that the total has finite support. -/
theorem finsum_negOnePow_mul_eq_sub_of_odd_shift {e a b : ℤ → ℕ} (d : ℤ) (hd : d.negOnePow = -1)
    (he : Function.HasFiniteSupport e) (h : ∀ i, e i = a i + b (i + d)) :
    (∑ᶠ i, (i.negOnePow : ℤ) * e i) =
      ∑ᶠ i, (i.negOnePow : ℤ) * ((a i : ℤ) - b i) := by
  let A (i : ℤ) := (i.negOnePow : ℤ) * a i
  let B (i : ℤ) := (i.negOnePow : ℤ) * b i
  have ha : Function.HasFiniteSupport A := by
    refine he.subset fun i hi hi' ↦ ?_
    have : e i = 0 := hi'
    rw [h] at this
    exact hi (by simp [A, (Nat.add_eq_zero_iff.mp this).1])
  have hb' : Function.HasFiniteSupport (fun i ↦ B (i + d)) := by
    refine he.subset fun i hi hi' ↦ ?_
    have : e i = 0 := hi'
    rw [h] at this
    exact hi (by simp [B, (Nat.add_eq_zero_iff.mp this).2])
  have hb : Function.HasFiniteSupport B :=
    Set.Finite.of_preimage (s := Function.support B) hb' (Equiv.addRight d).surjective
  calc
    _ = ∑ᶠ i, (A i - B (i + d)) := by
      refine finsum_congr fun i ↦ ?_
      simp [h, A, B, Int.negOnePow_add, hd, mul_add]
    _ = (∑ᶠ i, A i) - ∑ᶠ i, B i := by
      rw [finsum_sub_distrib ha hb', ← finsum_comp_equiv (Equiv.addRight d) (f := B)]
      rfl
    _ = _ := by
      rw [← finsum_sub_distrib ha hb]
      exact finsum_congr fun i ↦ (mul_sub _ _ _).symm
