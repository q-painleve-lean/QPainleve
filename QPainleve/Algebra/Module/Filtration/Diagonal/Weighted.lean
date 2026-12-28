/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank
public import QPainleve.Algebra.Module.Filtration.Diagonal.Projective
public import QPainleve.Algebra.Module.Filtration.Diagonal.Rank
import QPainleve.Algebra.BigOperators.Finset.Int
import QPainleve.Order.Int

/-! # Diagonal ranks on weighted bands -/

public section

namespace Submodule.HasDiagonalRank

open Module

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    {F : ι → ℤ → Submodule R M} {c : ι → ℤ} {r : ℕ}
    (H : HasDiagonalRank (fun i ↦ F i (c i)) r)

include H

/-- Enlarging the band raises the rank by the sum of the newly
admitted grade ranks. These ranks can vary with both the row and
the degree. -/
theorem of_le {l : ι → ℤ}
    (ha : ∀ i j, l i ≤ j → j < c i → F i (j + 1) ≤ F i j) (h : l ≤ c)
    (hf : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Module.Finite R
      ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Projective R
      ((F i j).Subquotient (F i (j + 1))))
    (d : ι → ℤ → ℕ) (hd : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), ∀ p : PrimeSpectrum R,
      rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i j) :
    HasDiagonalRank (fun i ↦ F i (l i)) (r + ∑ i, ∑ j : Set.Ico (l i) (c i), d i j) := by
  have hs : Function.Surjective (filtrationDiagonal F c) := by
    rw [filtrationDiagonal_def]
    exact H.surjective
  have hc : Module.Finite R (intersectionStep F c) := by
    rw [intersectionStep_def]
    exact H.finite
  have ht : Projective R (intersectionStep F c) := by
    rw [intersectionStep_def]
    exact H.projective
  constructor
  · exact Subquotient.surjective_pi_mkQ_of_le _ _
      (fun i ↦ filtrationInterval_le_of_steps (ha i) (h i)) H.surjective
  · rw [← intersectionStep_def]
    exact finite_intersectionStep_of_surjective ha h hs hc hf
  · rw [← intersectionStep_def]
    exact projective_intersectionStep_of_surjective ha h hs ht hp
  · intro p
    have hr := rankAtStalk_intersectionStep_eq_sum ha h hs hc inferInstance hf
      (fun i j hj ↦ by have := hp i j hj; infer_instance) p
    rw [intersectionStep_def F l, intersectionStep_def F c, H.rank] at hr
    rw [hr]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hd i j j.property p

/-- For constant ranks on rows, the rank gain is the weighted length
of the interval between the two bounds. -/
theorem lower {l : ι → ℤ}
    (ha : ∀ i j, l i ≤ j → j < c i → F i (j + 1) ≤ F i j) (h : l ≤ c)
    (hf : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Module.Finite R
      ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Projective R
      ((F i j).Subquotient (F i (j + 1))))
    (d : ι → ℕ) (hd : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), ∀ p : PrimeSpectrum R,
      rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i) :
    HasDiagonalRank (fun i ↦ F i (l i)) (r + ∑ i, (c i - l i).toNat * d i) := by
  simpa using H.of_le ha h hf hp (fun i _ ↦ d i) hd

/-- A nonnegative width on each row gives a weighted sequence of cuts.
Zero widths keep selected bounds fixed. -/
theorem weighted (b d : ι → ℕ) (n : ℕ)
    (ha : ∀ i j, c i - (n : ℤ) * b i ≤ j → j < c i → F i (j + 1) ≤ F i j)
    (hf : ∀ i, ∀ j ∈ Set.Ico (c i - (n : ℤ) * b i) (c i),
      Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (c i - (n : ℤ) * b i) (c i),
      Projective R ((F i j).Subquotient (F i (j + 1))))
    (hd : ∀ i, ∀ j ∈ Set.Ico (c i - (n : ℤ) * b i) (c i),
      ∀ p : PrimeSpectrum R, rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i) :
    HasDiagonalRank (fun i ↦ F i (c i - (n : ℤ) * b i)) (r + n * ∑ i, b i * d i) := by
  have hl : (fun i ↦ c i - (n : ℤ) * b i) ≤ c := fun i ↦ sub_le_self _ (by positivity)
  have he := H.lower ha hl hf hp d hd
  have hw (i : ι) : ((n : ℤ) * b i).toNat = n * b i := by
    rw [← Nat.cast_mul, Int.toNat_natCast]
  simpa [hw, Finset.mul_sum, mul_assoc] using he

/-- If the original cut has the prescribed index, every looser cut
has the rank predicted by the same signed index. -/
theorem lower_index {l : ι → ℤ}
    (ha : ∀ i j, l i ≤ j → j < c i → F i (j + 1) ≤ F i j) (h : l ≤ c)
    (hf : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Module.Finite R
      ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Projective R
      ((F i j).Subquotient (F i (j + 1))))
    (d : ι → ℕ) (hd : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), ∀ p : PrimeSpectrum R,
      rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i)
    {e : ℤ} (he : (r : ℤ) = e - ∑ i, c i * (d i : ℤ)) :
    ∃ s : ℕ, HasDiagonalRank (fun i ↦ F i (l i)) s ∧
      (s : ℤ) = e - ∑ i, l i * (d i : ℤ) := by
  refine ⟨_, H.lower ha h hf hp d hd, ?_⟩
  rw [Nat.cast_add, he, Finset.interval_index d h]

variable (ha : ∀ i, Antitone (F i))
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
  obtain ⟨s, hs, hr⟩ := H.lower_index (fun i j _ _ ↦ ha i (by omega)) hl (fun i j hj ↦ hf i j hj.2)
    (fun i j hj ↦ hp i j hj.2) d (fun i j hj ↦ hd i j hj.2) he
  refine ⟨hl, s, hs, ?_⟩
  simp only [hr, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sub_sub_eq_add_sub]
  abel

end Submodule.HasDiagonalRank
