/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Grade.Rank
public import QPainleve.Algebra.Module.Filtration.Diagonal.Finiteness
import QPainleve.Algebra.BigOperators.Finset.Int
import TauCeti.RingTheory.Flat.Pi

/-! # Flatness and stalk ranks at looser filtration cuts -/

public section

namespace Submodule

open Module Subquotient

section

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

omit [Fintype ι] in
include ha h hs ht hp in
/-- Moving to a looser cut preserves flatness when the reference diagonal
is surjective and the intervening grades are flat. -/
theorem flat_intersectionStep_of_surjective [Finite ι] :
    Module.Flat R (intersectionStep F l) := by
  rw [filtrationDiagonal_def] at hs
  have hpi (i : ι) := flat_filtrationInterval (F := F i)
    (ha i) (h i) (fun j hj hk ↦ hp i j ⟨hj, hk⟩)
  have hl (i : ι) := filtrationInterval_le_of_steps (ha i) (h i)
  have he := exact_inclusion_restriction (fun i ↦ F i (l i)) (fun i ↦ F i (c i)) hl
  rw [intersectionStep_def] at ht ⊢
  exact he.flat_of_injective_of_surjective (inclusion_injective _)
    (surjective_restriction_of_surjective_pi_mkQ _ _ hl hs)

include ha h hs hc ht hf hp

/-- At every prime the increment in rank is exactly the sum of the
new grade ranks. The original kernel need only be finite flat. -/
theorem rankAtStalk_intersectionStep_eq_sum (p : PrimeSpectrum R) :
    rankAtStalk (intersectionStep F l) p =
      rankAtStalk (intersectionStep F c) p +
        ∑ i, ∑ j : Set.Ico (l i) (c i),
          rankAtStalk ((F i j).Subquotient (F i (j + 1))) p := by
  have hh := finite_intersectionStep_of_surjective ha h hs hc hf
  have hfl := flat_intersectionStep_of_surjective ha h hs ht hp
  rw [filtrationDiagonal_def] at hs
  have hfi (i : ι) := finite_filtrationInterval (R := R)
    (ha i) (h i) (fun j hj hk ↦ hf i j ⟨hj, hk⟩)
  have hpi (i : ι) := flat_filtrationInterval (F := F i)
    (ha i) (h i) (fun j hj hk ↦ hp i j ⟨hj, hk⟩)
  have hl (i : ι) := filtrationInterval_le_of_steps (ha i) (h i)
  have he := exact_inclusion_restriction (fun i ↦ F i (l i)) (fun i ↦ F i (c i)) hl
  have hi := inclusion_injective (iInf_mono (show (fun i ↦ F i (c i)) ≤
    (fun i ↦ F i (l i)) from hl))
  have hr := surjective_restriction_of_surjective_pi_mkQ _ _ hl hs
  rw [intersectionStep_def] at hc hh hfl ⊢
  rw [intersectionStep_def F c]
  rw [he.rankAtStalk_eq_add_of_flat hi hr p, rankAtStalk_pi, finsum_eq_sum_of_fintype]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ rankAtStalk_filtrationInterval_eq_sum
    (ha i) (hf i) (hp i) (h i) p

end

section

variable {ι A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    {P : ι → ℤ → Submodule A M} {c l : ι → ℤ}
    (ha : ∀ i j, c i ≤ j → j < l i → P i (j + 1) ≤ P i j)
    (hr : ∀ i, l i ≤ c i → P i (c i) ≤ P i (l i))

variable [Finite ι] (hl : IndependentLifts (fun i ↦ P i (c i)) (fun i ↦ P i (l i)))

include ha hr hl

/-- The rank is a sum over the increasing intervals only. This also covers
an empty family of bounds and does not assume constant grade ranks. -/
theorem rankAtStalk_intersectionStep_subquotient {R : Type*} [CommRing R] [SMul R A]
    [Module R M] [IsScalarTower R A M]
    (hf : ∀ i, ∀ j ∈ Set.Ico (c i) (l i), Module.Finite R
      ((P i j).Subquotient (P i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (c i) (l i), Module.Flat R
      ((P i j).Subquotient (P i (j + 1)))) (p : PrimeSpectrum R) :
    rankAtStalk ((intersectionStep P c).Subquotient (intersectionStep P l)) p =
      ∑ᶠ i, ∑ j : Set.Ico (c i) (l i),
        rankAtStalk ((P i j).Subquotient (P i (j + 1))) p := by
  have hfin i := finite_filtrationInterval_of_reverse_le (ha i) (hr i) (hf i)
  have hflat i : Module.Flat R ((P i (c i)).Subquotient (P i (l i))) :=
    filtrationInterval_cases (hr i)
      (fun h ↦ flat_filtrationInterval (ha i) h fun j hj hj' ↦ hp i j ⟨hj, hj'⟩)
      (fun _ _ ↦ inferInstance)
  rw [intersectionStep_def, intersectionStep_def,
    rankAtStalk_eq_of_equiv ((simultaneousEquiv _ _ hl).restrictScalars R), rankAtStalk_pi]
  refine finsum_congr fun i ↦ filtrationInterval_cases (hr i)
    (fun h ↦ rankAtStalk_filtrationInterval_eq_sum (ha i) (hf i) (hp i) h p) ?_
  intro h _
  simp [Set.Ico_eq_empty_of_le h]

end

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    {F : ι → ℤ → Submodule R M} {c l : ι → ℤ} {d : ι → ℕ}

/-- The intersection rank corrected by the weighted cut is the same at
any two surjective cuts. Only grades between the two bounds enter the
comparison, and their ranks only need to be known at the given prime. -/
theorem rankAtStalk_intersectionStep_add_sum_eq
    (hc : Function.Surjective (filtrationDiagonal F c))
    (hl : Function.Surjective (filtrationDiagonal F l))
    [Module.Finite R (intersectionStep F c)] [Module.Flat R (intersectionStep F c)]
    [Module.Finite R (intersectionStep F l)] [Module.Flat R (intersectionStep F l)]
    (p : PrimeSpectrum R)
    (h : ∀ i, ∀ j ∈ Set.Ico (min (c i) (l i)) (max (c i) (l i)),
      F i (j + 1) ≤ F i j ∧ Module.Finite R ((F i j).Subquotient (F i (j + 1))) ∧
        Module.Flat R ((F i j).Subquotient (F i (j + 1))) ∧
        rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i) :
    (rankAtStalk (intersectionStep F c) p : ℤ) + ∑ i, c i * d i =
      (rankAtStalk (intersectionStep F l) p : ℤ) + ∑ i, l i * d i := by
  let a := c ⊓ l
  have H (b : ι → ℤ) (hab : a ≤ b) (hb : b ≤ c ⊔ l)
      (hs : Function.Surjective (filtrationDiagonal F b))
      [Module.Finite R (intersectionStep F b)] [Module.Flat R (intersectionStep F b)] :
      (rankAtStalk (intersectionStep F a) p : ℤ) + ∑ i, a i * d i =
        (rankAtStalk (intersectionStep F b) p : ℤ) + ∑ i, b i * d i := by
    have hu i : Set.Ico (a i) (b i) ⊆ Set.Ico (min (c i) (l i)) (max (c i) (l i)) :=
      Set.Ico_subset_Ico le_rfl (hb i)
    rw [rankAtStalk_intersectionStep_eq_sum
      (fun i j hj hj' ↦ (h i j (hu i ⟨hj, hj'⟩)).1) hab hs inferInstance inferInstance
      (fun i j hj ↦ (h i j (hu i hj)).2.1) (fun i j hj ↦ (h i j (hu i hj)).2.2.1) p,
      Nat.cast_add, ← eq_sub_iff_add_eq]
    have he (i) (j : Set.Ico (a i) (b i)) := (h i j (hu i j.property)).2.2.2
    simpa [he, Int.card_Ico] using
      Finset.interval_index d hab
        ((rankAtStalk (intersectionStep F b) p : ℤ) + ∑ i, b i * d i)
  exact (H c inf_le_left le_sup_left hc).symm.trans (H l inf_le_right le_sup_right hl)

end Submodule
