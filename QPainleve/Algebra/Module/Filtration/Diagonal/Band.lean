/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Weighted
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Diagonal
import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.BaseChange
import QPainleve.Order.Int
import TauCeti.RingTheory.Flat.Pi

/-! # Weighted intersections and their adjacent intervals after base change

For a bound at which the diagonal is surjective, widths at
different rows can grow at different rates. A zero width is allowed when
the corresponding bound is already low enough. The base change may be
nonflat.
-/

public section

namespace Submodule

open Module Subquotient

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A surjective diagonal with flat earlier grades detects flatness of
the ambient module on its kernel. The kernel need not be finite. -/
theorem flat_iff_intersectionStep_of_surjective [Finite ι]
    {F : ι → ℤ → Submodule R M} {c : ι → ℤ} (ha : ∀ i, Antitone (F i))
    (hex : ∀ i, ⨆ j, F i j = ⊤)
    (hp : ∀ i, ∀ j < c i, Module.Flat R ((F i j).Subquotient (F i (j + 1))))
    (hs : Function.Surjective (filtrationDiagonal F c)) :
    Module.Flat R M ↔ Module.Flat R (intersectionStep F c) := by
  have ht (i : ι) := flat_quotient_of_flat_grades (ha i) (hex i) (hp i)
  rw [intersectionStep_def]
  rw [filtrationDiagonal_def] at hs
  exact flat_iff_iInf_of_surjective_diagonal (fun i ↦ F i (c i)) hs

namespace HasDiagonalRank

variable [Fintype ι]
    {r : ℕ} {F : ι → ℤ → Submodule R M} {c : ι → ℤ}
    (H : HasDiagonalRank (fun i ↦ F i (c i)) r) (ha : ∀ i, Antitone (F i))
    (hf : ∀ i, ∀ j < c i, Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j < c i, Projective R ((F i j).Subquotient (F i (j + 1))))
    {d : ι → ℕ} (hd : ∀ i, ∀ j < c i, ∀ p : PrimeSpectrum R,
      rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i)

include H ha hf hp hd

/-- All sufficiently wide weighted bands have the expected rank. Fixed
rows can be kept at any bound below the original cut. -/
theorem eventually_weighted (l : ι → ℤ) (b : ι → ℕ)
    (hb : ∀ i, b i = 0 → l i ≤ c i)
    {e : ℤ} (he : (r : ℤ) = e - ∑ i, c i * (d i : ℤ)) :
    ∃ n : ℕ, ∀ k : ℕ, n ≤ k →
      (fun i ↦ l i - (k : ℤ) * b i) ≤ c ∧
      ∃ s : ℕ, HasDiagonalRank (fun i ↦ F i (l i - (k : ℤ) * b i)) s ∧
        (s : ℤ) = e - (∑ i, l i * (d i : ℤ)) + k * ∑ i, (b i : ℤ) * d i := by
  obtain ⟨n, hn⟩ := Int.exists_uniform_lower (c - l)
  refine ⟨n, fun k hk ↦ ?_⟩
  have hl : (fun i ↦ l i - (k : ℤ) * b i) ≤ c := by
    intro i
    by_cases h : b i = 0
    · simpa [h] using hb i h
    have hu : -(n : ℤ) ≤ c i - l i := hn i
    have hv := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero h)
    dsimp
    rw [← Nat.cast_mul]
    omega
  obtain ⟨s, hs, hr⟩ := H.lower_index ha hl (fun i j hj ↦ hf i j hj.2)
    (fun i j hj ↦ hp i j hj.2) d (fun i j hj ↦ hd i j hj.2) he
  refine ⟨hl, s, hs, ?_⟩
  simp only [hr, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sub_sub_eq_add_sub]
  abel

/-- The same threshold and ranks work over every coefficient algebra.
The adjacent band map is the canonical simultaneous restriction on
recomputed intersections. -/
theorem eventually_weighted_baseChange (hex : ∀ i, ⨆ j, F i j = ⊤)
    (l : ι → ℤ) (b : ι → ℕ) (hb : ∀ i, b i = 0 → l i ≤ c i)
    {e : ℤ} (he : (r : ℤ) = e - ∑ i, c i * (d i : ℤ)) :
    ∃ n : ℕ, ∀ k : ℕ, n ≤ k → ∃ s : ℕ,
      (s : ℤ) = e - (∑ i, l i * (d i : ℤ)) + k * ∑ i, (b i : ℤ) * d i ∧
      ∀ (S : Type*) [CommRing S] [Algebra R S],
        let W (a : ℕ) := fun i ↦ (F i (l i - (a : ℤ) * b i)).baseChange S
        HasDiagonalRank (W k) s ∧ Function.Bijective (simultaneous (W (k + 1)) (W k)) := by
  obtain ⟨n, hn⟩ := H.eventually_weighted ha hf hp hd l b hb he
  refine ⟨n, fun k hk ↦ ?_⟩
  obtain ⟨hl, s, hs, hr⟩ := hn k hk
  let W (a : ℕ) := fun i ↦ F i (l i - (a : ℤ) * b i)
  have hw : W k ≤ W (k + 1) := by
    intro i
    apply ha i
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    omega
  have ht (i : ι) : Module.Flat R (M ⧸ W k i) := by
    apply flat_quotient_of_flat_grades (ha i) (hex i)
    intro j hj
    have := hp i j (hj.trans_le (hl i))
    infer_instance
  exact ⟨s, hr, fun S _ _ ↦ ⟨hs.baseChange S,
    simultaneous_bijective_baseChange S hw hs.surjective⟩⟩

end HasDiagonalRank

end Submodule
