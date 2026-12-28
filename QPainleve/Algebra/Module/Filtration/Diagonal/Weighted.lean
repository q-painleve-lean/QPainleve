/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank
public import QPainleve.Algebra.Module.Filtration.Diagonal.Projective
import QPainleve.Algebra.BigOperators.Finset.Int

/-! # Diagonal ranks on weighted bands -/

public section

namespace Submodule.HasDiagonalRank

open Module

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    {F : ι → ℤ → Submodule R M} {c : ι → ℤ} {r : ℕ}
    (H : HasDiagonalRank (fun i ↦ F i (c i)) r) (ha : ∀ i, Antitone (F i))

include H ha

/-- Enlarging the band raises the rank by the sum of the newly
admitted grade ranks. These ranks can vary with both the row and
the degree. -/
theorem of_le {l : ι → ℤ} (h : l ≤ c)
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
  · rw [← filtrationDiagonal_def]
    exact surjective_filtrationDiagonal_of_le ha h hs
  · rw [← intersectionStep_def]
    exact finite_intersectionStep_of_surjective ha h hs hc hf
  · rw [← intersectionStep_def]
    exact projective_intersectionStep_of_surjective ha h hs ht hp
  · intro p
    have hr := rankAtStalk_intersectionStep_eq_sum ha h hs hc inferInstance hf hp p
    rw [intersectionStep_def F l, intersectionStep_def F c, H.rank] at hr
    rw [hr]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hd i j j.property p

/-- For constant ranks on rows, the rank gain is the weighted length
of the interval between the two bounds. -/
theorem lower {l : ι → ℤ} (h : l ≤ c)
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
theorem lower_index {l : ι → ℤ} (h : l ≤ c)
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

end Submodule.HasDiagonalRank
