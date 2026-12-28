/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.Algebra.Module.Filtration.Grade.Rank
import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Splitting
import QPainleve.Algebra.Module.Filtration.Interval
import TauCeti.RingTheory.Spectrum.Prime.Rank.Exact

/-! # Finite projective intersections at looser bounds -/

public section

namespace Submodule

open Module Subquotient

section

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {F : ι → ℤ → Submodule R M} {l c : ι → ℤ}
    (ha : ∀ i, Antitone (F i)) (h : l ≤ c)
    (hs : Function.Surjective (filtrationDiagonal F c))

include ha h hs

/-- All the local intervals lift together when the tighter diagonal
is surjective. No finiteness of the index set is needed. -/
theorem surjective_restriction_of_filtrationDiagonal :
    Function.Surjective (restriction (fun i ↦ F i (l i)) (fun i ↦ F i (c i))) := by
  rw [filtrationDiagonal_def] at hs
  exact surjective_restriction_of_surjective_pi_mkQ _ _ (fun i ↦ ha i (h i)) hs

/-- The diagonal at every looser bound is surjective. -/
theorem surjective_filtrationDiagonal_of_le :
    Function.Surjective (filtrationDiagonal F l) := by
  rw [filtrationDiagonal_def] at hs ⊢
  exact surjective_pi_mkQ_of_le _ _ (fun i ↦ ha i (h i)) hs

variable [Finite ι]

/-- A finite intersection remains finite after adjoining a finite band
of finite grades, even over a non-Noetherian ring. -/
theorem finite_intersectionStep_of_surjective
    (hc : Module.Finite R (intersectionStep F c))
    (hf : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Module.Finite R
      ((F i j).Subquotient (F i (j + 1)))) :
    Module.Finite R (intersectionStep F l) := by
  have ht (i : ι) := finite_filtrationInterval (ha i)
    (fun j hj ↦ hf i j (Finset.mem_Ico.mp hj)) (h i)
  rw [intersectionStep_def] at hc ⊢
  exact finite_iInf_of_surjective_restriction _ _ (fun i ↦ ha i (h i))
    (surjective_restriction_of_filtrationDiagonal ha h hs)

/-- Projectivity propagates independently of finite generation. -/
theorem projective_intersectionStep_of_surjective
    (hc : Projective R (intersectionStep F c))
    (hp : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Projective R
      ((F i j).Subquotient (F i (j + 1)))) :
    Projective R (intersectionStep F l) := by
  have ht (i : ι) := projective_filtrationInterval (F := F i)
    (fun j _ _ ↦ ha i (by omega)) (h i) (fun j hj hk ↦ hp i j ⟨hj, hk⟩)
  rw [intersectionStep_def] at hc ⊢
  exact projective_iInf_of_surjective_restriction _ _ (fun i ↦ ha i (h i))
    (surjective_restriction_of_filtrationDiagonal ha h hs)

end

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    {F : ι → ℤ → Submodule R M} {l c : ι → ℤ}
    (ha : ∀ i, Antitone (F i)) (h : l ≤ c)
    (hs : Function.Surjective (filtrationDiagonal F c))
    (hc : Module.Finite R (intersectionStep F c))
    (ht : Module.Flat R (intersectionStep F c))
    (hf : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Module.Finite R
      ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Projective R
      ((F i j).Subquotient (F i (j + 1))))

include ha h hs hc ht hf hp

/-- At every prime the increment in rank is exactly the sum of the
new grade ranks. The original kernel need only be finite flat. -/
theorem rankAtStalk_intersectionStep_eq_sum (p : PrimeSpectrum R) :
    rankAtStalk (intersectionStep F l) p =
      rankAtStalk (intersectionStep F c) p +
        ∑ i, ∑ j : Set.Ico (l i) (c i),
          rankAtStalk ((F i j).Subquotient (F i (j + 1))) p := by
  have hfi (i : ι) := finite_filtrationInterval (ha i)
    (fun j hj ↦ hf i j (Finset.mem_Ico.mp hj)) (h i)
  have hpi (i : ι) := projective_filtrationInterval (F := F i)
    (fun j _ _ ↦ ha i (by omega)) (h i) (fun j hj hk ↦ hp i j ⟨hj, hk⟩)
  have hh := finite_intersectionStep_of_surjective ha h hs hc hf
  have he := exact_inclusion_restriction (fun i ↦ F i (l i)) (fun i ↦ F i (c i))
    (fun i ↦ ha i (h i))
  have hi := inclusion_injective (iInf_mono (show (fun i ↦ F i (c i)) ≤
    (fun i ↦ F i (l i)) from fun i ↦ ha i (h i)))
  have hr := surjective_restriction_of_filtrationDiagonal ha h hs
  rw [intersectionStep_def] at ht hh ⊢
  rw [intersectionStep_def F c]
  have := he.flat_of_injective_of_surjective hi hr
  rw [he.rankAtStalk_eq_add hi hr, Pi.add_apply, rankAtStalk_pi, finsum_eq_sum_of_fintype]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ rankAtStalk_filtrationInterval_eq_sum
    (fun j _ _ ↦ ha i (by omega)) (hf i) (hp i) (h i) p

/-- Constant grade ranks give a linear formula in the widths of the bands. -/
theorem rankAtStalk_intersectionStep (p : PrimeSpectrum R) (d : ι → ℕ)
    (hd : ∀ i, ∀ j ∈ Set.Ico (l i) (c i),
      rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i) :
    rankAtStalk (intersectionStep F l) p =
      rankAtStalk (intersectionStep F c) p + ∑ i, (c i - l i).toNat * d i := by
  rw [rankAtStalk_intersectionStep_eq_sum ha h hs hc ht hf hp]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [fun j : Set.Ico (l i) (c i) ↦ hd i j j.property]

end Submodule
