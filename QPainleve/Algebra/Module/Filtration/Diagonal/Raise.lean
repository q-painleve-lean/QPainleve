/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.Algebra.Module.Filtration.Diagonal.Weighted
import QPainleve.Algebra.BigOperators.Finset.Int
import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Partial

/-!
# Raising the lower bounds of a surjective diagonal

At a tighter surjective cut, restriction onto the intervening intervals is
split surjective when the intervals are projective. Thus the tighter kernel
is finite projective whenever the looser one is. The signed index is the
same at any two surjective cuts, even for incomparable bounds.
-/

public section

namespace Submodule.HasDiagonalRank

open Module Subquotient LinearMap

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    {F : ι → ℤ → Submodule R M} {l c : ι → ℤ} {r : ℕ}

/-- At a tighter surjective cut subtract the ranks of the intervening
grades. They are allowed to vary with both the row and the degree. -/
theorem of_ge (H : HasDiagonalRank (fun i ↦ F i (l i)) r)
    (ha : ∀ i j, l i ≤ j → j < c i → F i (j + 1) ≤ F i j) (h : l ≤ c)
    (hs : Function.Surjective (filtrationDiagonal F c))
    (hf : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Module.Finite R
      ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Projective R
      ((F i j).Subquotient (F i (j + 1))))
    (d : ι → ℤ → ℕ) (hd : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), ∀ p : PrimeSpectrum R,
      rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i j) :
    HasDiagonalRank (fun i ↦ F i (c i)) (r - ∑ i, ∑ j : Set.Ico (l i) (c i), d i j) := by
  let P i := F i (l i)
  let Q i := F i (c i)
  have hl : Q ≤ P := fun i ↦ filtrationInterval_le_of_steps (ha i) (h i)
  have ht (i : (Set.univ : Set ι)) : Projective R ((P i.val).Subquotient (Q i.val)) :=
    projective_filtrationInterval (F := F i) (ha i) (h i) fun j hj hk ↦ hp i j ⟨hj, hk⟩
  have hs' := hs
  rw [filtrationDiagonal_def] at hs'
  have hr := surjective_restriction_of_surjective_pi_mkQ P Q hl hs'
  obtain ⟨e, -, -⟩ := exists_linearEquiv_prod_restriction (s := Set.univ) hl (by simp) hr
  have := H.finite
  have := H.projective
  have := Module.Finite.equiv e
  have := Projective.of_equiv e
  let T := ∀ i : (Set.univ : Set ι), (P i.val).Subquotient (Q i.val)
  have htq := Module.Finite.of_surjective (LinearMap.fst R ↥(iInf Q) T) fst_surjective
  have hpq := Projective.of_split (LinearMap.inl R ↥(iInf Q) T) (LinearMap.fst R _ _)
    (fst_comp_inl _ _ _)
  refine ⟨hs', htq, hpq, fun p ↦ ?_⟩
  have hc : Module.Finite R (intersectionStep F c) := by rw [intersectionStep_def]; exact htq
  have ht : Module.Flat R (intersectionStep F c) := by
    rw [intersectionStep_def]
    infer_instance
  have heq := rankAtStalk_intersectionStep_eq_sum ha h hs hc ht hf
    (fun i j hj ↦ by have := hp i j hj; infer_instance) p
  rw [intersectionStep_def, intersectionStep_def, H.rank] at heq
  have hd' : (∑ i, ∑ j : Set.Ico (l i) (c i), rankAtStalk
      ((F i j).Subquotient (F i (j + 1))) p) = ∑ i, ∑ j : Set.Ico (l i) (c i), d i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hd i j j.property p
  rw [heq, hd', Nat.add_sub_cancel]

/-- At a surjective cut the signed index determines the rank, with no
ordering required between the two bounds. Only the intervening grades
enter the hypotheses. -/
theorem of_surjective_eq_sum [Nontrivial R] (H : HasDiagonalRank (fun i ↦ F i (c i)) r)
    (ha : ∀ i j, min (l i) (c i) ≤ j → j < max (l i) (c i) → F i (j + 1) ≤ F i j)
    (hs : Function.Surjective (filtrationDiagonal F l))
    (hf : ∀ i, ∀ j ∈ Set.Ico (min (l i) (c i)) (max (l i) (c i)), Module.Finite R
      ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (min (l i) (c i)) (max (l i) (c i)), Projective R
      ((F i j).Subquotient (F i (j + 1))))
    (d : ι → ℤ → ℕ) (hd : ∀ i, ∀ j ∈ Set.Ico (min (l i) (c i)) (max (l i) (c i)),
      ∀ p : PrimeSpectrum R, rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i j) :
    ∃ s : ℕ, HasDiagonalRank (fun i ↦ F i (l i)) s ∧
      (s : ℤ) = (r : ℤ) +
        ↑(∑ i, ∑ j : Set.Ico (min (l i) (c i)) (c i), d i j) -
        ↑(∑ i, ∑ j : Set.Ico (min (l i) (c i)) (l i), d i j) := by
  have hc (i) : Set.Ico ((l ⊓ c) i) (c i) ⊆ Set.Ico (min (l i) (c i)) (max (l i) (c i)) :=
    Set.Ico_subset_Ico le_rfl (le_max_right _ _)
  have hl (i) : Set.Ico ((l ⊓ c) i) (l i) ⊆ Set.Ico (min (l i) (c i)) (max (l i) (c i)) :=
    Set.Ico_subset_Ico le_rfl (le_max_left _ _)
  have ht := H.of_le (l := l ⊓ c) (fun i j hj hk ↦
      ha i j hj (hc i ⟨hj, hk⟩).2)
    inf_le_right (fun i j hj ↦ hf i j (hc i hj)) (fun i j hj ↦ hp i j (hc i hj))
    d (fun i j hj ↦ hd i j (hc i hj))
  have hm := ht.of_ge (c := l) (fun i j hj hk ↦
      ha i j hj (hl i ⟨hj, hk⟩).2) inf_le_left hs
    (fun i j hj ↦ hf i j (hl i hj)) (fun i j hj ↦ hp i j (hl i hj))
    d (fun i j hj ↦ hd i j (hl i hj))
  have hback := hm.of_le (l := l ⊓ c) (fun i j hj hk ↦
      ha i j hj (hl i ⟨hj, hk⟩).2) inf_le_left
    (fun i j hj ↦ hf i j (hl i hj)) (fun i j hj ↦ hp i j (hl i hj))
    d (fun i j hj ↦ hd i j (hl i hj))
  refine ⟨_, hm, ?_⟩
  have heq := congrArg (Nat.cast : ℕ → ℤ) (hback.unique ht)
  rw [Nat.cast_add, Nat.cast_add] at heq
  exact eq_sub_of_add_eq heq

/-- For constant ranks on each row, the signed sum of the intervening
grades recovers the weighted formula at the new cut. -/
theorem index_eq_of_constant_grades {e : ℤ} {d : ι → ℕ}
    (he : (r : ℤ) = e - ∑ i, c i * (d i : ℤ)) (l : ι → ℤ) :
    (r : ℤ) + ↑(∑ i, ∑ _ : Set.Ico (min (l i) (c i)) (c i), d i) -
      ↑(∑ i, ∑ _ : Set.Ico (min (l i) (c i)) (l i), d i) =
      e - ∑ i, l i * (d i : ℤ) := by
  rw [sub_eq_iff_eq_add, he]
  simpa using
    (Finset.interval_index d (show l ⊓ c ≤ c from inf_le_right) e).trans
      (Finset.interval_index d (show l ⊓ c ≤ l from inf_le_left) e).symm

/-- At a surjective cut the weighted index determines the rank for constant grades. -/
theorem of_surjective_index [Nontrivial R] (H : HasDiagonalRank (fun i ↦ F i (c i)) r)
    (ha : ∀ i j, min (l i) (c i) ≤ j → j < max (l i) (c i) → F i (j + 1) ≤ F i j)
    (hs : Function.Surjective (filtrationDiagonal F l))
    (hf : ∀ i, ∀ j ∈ Set.Ico (min (l i) (c i)) (max (l i) (c i)), Module.Finite R
      ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (min (l i) (c i)) (max (l i) (c i)), Projective R
      ((F i j).Subquotient (F i (j + 1))))
    (d : ι → ℕ) (hd : ∀ i, ∀ j ∈ Set.Ico (min (l i) (c i)) (max (l i) (c i)),
      ∀ p : PrimeSpectrum R, rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i)
    {e : ℤ} (he : (r : ℤ) = e - ∑ i, c i * (d i : ℤ)) :
    ∃ s : ℕ, HasDiagonalRank (fun i ↦ F i (l i)) s ∧
      (s : ℤ) = e - ∑ i, l i * (d i : ℤ) := by
  obtain ⟨s, hs, hsum⟩ := H.of_surjective_eq_sum ha hs hf hp (fun i _ ↦ d i) hd
  exact ⟨s, hs, hsum.trans (index_eq_of_constant_grades (c := c) (d := d) he l)⟩

end Submodule.HasDiagonalRank
