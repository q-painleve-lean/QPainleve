/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import QPainleve.Algebra.Module.Filtration.Shift

/-!
# Polynomial endomorphisms of a shifted filtration
-/

public section

open Polynomial

namespace Module.End

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {P : ℤ → Submodule R M} {X Z F : Module.End R M} {a b c : ℤ}

/-- Bound a polynomial shift using the two ends of the exponent interval.
No commutation relation between the three operators is required. -/
theorem pow_aeval_apply_mem (ha : Antitone P) (hf : ∀ s, (P s).map F ≤ P (s + a))
    (hx : ∀ s, (P s).map X ≤ P (s + b)) (hz : ∀ s, (P s).map Z ≤ P (s + c))
    (p : R[X]) (N : ℕ) {s t : ℤ} (h₀ : t ≤ s + a + N * c)
    (h₁ : t ≤ s + a + p.natDegree * b + N * c) {x : M} (hs : x ∈ P s) :
    (Z ^ N) (aeval X p (F x)) ∈ P t := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [LinearMap.smul_apply, map_smul]
  apply Submodule.smul_mem
  apply ha _ (pow_mem_shift hz (pow_mem_shift hx (hf s (Submodule.mem_map_of_mem hs)) i) N)
  have hi' : (i : ℤ) ≤ p.natDegree := Int.ofNat_le.mpr (Finset.mem_range_succ_iff.mp hi)
  rcases le_total b 0 with hb | hb
  · have := mul_le_mul_of_nonpos_right hi' hb
    omega
  · have := mul_nonneg (Int.natCast_nonneg i) hb
    omega

end Module.End
