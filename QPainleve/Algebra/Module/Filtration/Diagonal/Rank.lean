/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Grade.Rank
public import QPainleve.Algebra.Module.Filtration.Diagonal.Finiteness
import TauCeti.RingTheory.Flat.Pi

/-! # Stalk ranks at looser filtration cuts -/

public section

namespace Submodule

open Module Subquotient

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    {F : ι → ℤ → Submodule R M} {l c : ι → ℤ}
    (ha : ∀ i j, l i ≤ j → j < c i → F i (j + 1) ≤ F i j) (h : l ≤ c)
    (hs : Function.Surjective (filtrationDiagonal F c))
    (hc : Module.Finite R (intersectionStep F c))
    (ht : Module.Flat R (intersectionStep F c))
    (hf : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Module.Finite R
      ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Module.Flat R
      ((F i j).Subquotient (F i (j + 1))))

include ha h hs hc ht hf hp

/-- At every prime the increment in rank is exactly the sum of the
new grade ranks. The original kernel need only be finite flat. -/
theorem rankAtStalk_intersectionStep_eq_sum (p : PrimeSpectrum R) :
    rankAtStalk (intersectionStep F l) p =
      rankAtStalk (intersectionStep F c) p +
        ∑ i, ∑ j : Set.Ico (l i) (c i),
          rankAtStalk ((F i j).Subquotient (F i (j + 1))) p := by
  have hh := finite_intersectionStep_of_surjective ha h hs hc hf
  rw [filtrationDiagonal_def] at hs
  have hfi (i : ι) := finite_filtrationInterval_of_steps (R := R)
    (ha i) (h i) (fun j hj hk ↦ hf i j ⟨hj, hk⟩)
  have hpi (i : ι) := flat_filtrationInterval (F := F i)
    (ha i) (h i) (fun j hj hk ↦ hp i j ⟨hj, hk⟩)
  have hl (i : ι) := filtrationInterval_le_of_steps (ha i) (h i)
  have he := exact_inclusion_restriction (fun i ↦ F i (l i)) (fun i ↦ F i (c i)) hl
  have hi := inclusion_injective (iInf_mono (show (fun i ↦ F i (c i)) ≤
    (fun i ↦ F i (l i)) from hl))
  have hr := surjective_restriction_of_surjective_pi_mkQ _ _ hl hs
  rw [intersectionStep_def] at hc ht hh ⊢
  rw [intersectionStep_def F c]
  have := he.flat_of_injective_of_surjective hi hr
  rw [he.rankAtStalk_eq_add_of_flat hi hr p, rankAtStalk_pi, finsum_eq_sum_of_fintype]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ rankAtStalk_filtrationInterval_eq_sum
    (ha i) (hf i) (hp i) (h i) p

end Submodule
