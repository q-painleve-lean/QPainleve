/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.Algebra.Module.Filtration.Grade.Rank

/-!
# Intervals between simultaneous bounds

Only those indices where the second cut is strictly higher contribute.
Neither full intersection needs to be finite. Independent lifts suffice,
and follow from one surjective diagonal at the common refinement.
-/

public section

namespace Submodule

open Module Subquotient

section

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P : ι → ℤ → Submodule R M} {c l : ι → ℤ}
    (ha : ∀ i, Antitone (P i))
    (hl : IndependentLifts (fun i ↦ P i (c i)) (fun i ↦ P i (l i)))

include ha in
/-- Surjectivity at the pointwise maximum supplies independent lifts
even when the two cuts cross. -/
theorem independentLifts_of_surjective_filtrationDiagonal_sup
    (hs : Function.Surjective (filtrationDiagonal P (c ⊔ l))) :
    IndependentLifts (fun i ↦ P i (c i)) (fun i ↦ P i (l i)) := by
  rw [filtrationDiagonal_def] at hs
  exact (independentLifts_of_surjective_pi_mkQ _ _
    (fun i ↦ ha i (le_sup_left (a := c) (b := l) i)) hs).mono fun i ↦ ha i le_sup_right

variable [Finite ι]

include ha hl

/-- Only the grades crossed in the increasing direction need be finite. -/
theorem finite_intersectionStep_subquotient
    (hf : ∀ i, ∀ j ∈ Set.Ico (c i) (l i), Module.Finite R
      ((P i j).Subquotient (P i (j + 1)))) :
    Module.Finite R ((intersectionStep P c).Subquotient (intersectionStep P l)) := by
  have h i : Module.Finite R ((P i (c i)).Subquotient (P i (l i))) := by
    rcases le_total (c i) (l i) with h | h
    · exact finite_filtrationInterval (fun _ _ _ ↦ ha i (Int.le_add_one le_rfl)) h
        fun j hj hj' ↦ hf i j ⟨hj, hj'⟩
    · have := Subquotient.subsingleton_iff.mpr (ha i h)
      infer_instance
  rw [intersectionStep_def, intersectionStep_def]
  exact Module.Finite.equiv (simultaneousEquiv _ _ hl).symm

/-- Projectivity of a simultaneous interval requires no finiteness of
individual grades or of the ambient module. -/
theorem projective_intersectionStep_subquotient
    (hp : ∀ i, ∀ j ∈ Set.Ico (c i) (l i), Projective R
      ((P i j).Subquotient (P i (j + 1)))) :
    Projective R ((intersectionStep P c).Subquotient (intersectionStep P l)) := by
  have h i : Projective R ((P i (c i)).Subquotient (P i (l i))) := by
    rcases le_total (c i) (l i) with h | h
    · exact projective_filtrationInterval (fun _ _ _ ↦ ha i (Int.le_add_one le_rfl)) h
        fun j hj hj' ↦ hp i j ⟨hj, hj'⟩
    · have := Subquotient.subsingleton_iff.mpr (ha i h)
      infer_instance
  rw [intersectionStep_def, intersectionStep_def]
  exact Projective.of_equiv (simultaneousEquiv _ _ hl).symm

end

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]
    {P : ι → ℤ → Submodule R M} {c l : ι → ℤ}

/-- The rank is a sum over the increasing intervals only. This also covers
an empty family of bounds and does not assume constant grade ranks. -/
theorem rankAtStalk_intersectionStep_subquotient
    (ha : ∀ i, Antitone (P i))
    (hl : IndependentLifts (fun i ↦ P i (c i)) (fun i ↦ P i (l i)))
    (hf : ∀ i, ∀ j ∈ Set.Ico (c i) (l i), Module.Finite R
      ((P i j).Subquotient (P i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (c i) (l i), Module.Flat R
      ((P i j).Subquotient (P i (j + 1)))) (p : PrimeSpectrum R) :
    rankAtStalk ((intersectionStep P c).Subquotient (intersectionStep P l)) p =
      ∑ᶠ i, ∑ j : Set.Ico (c i) (l i),
        rankAtStalk ((P i j).Subquotient (P i (j + 1))) p := by
  have h i :
      Module.Finite R ((P i (c i)).Subquotient (P i (l i))) ∧
      Module.Flat R ((P i (c i)).Subquotient (P i (l i))) ∧
      rankAtStalk ((P i (c i)).Subquotient (P i (l i))) p =
        ∑ j : Set.Ico (c i) (l i), rankAtStalk ((P i j).Subquotient (P i (j + 1))) p := by
    rcases le_total (c i) (l i) with h | h
    · have ht (j) (_ : c i ≤ j) (_ : j < l i) := ha i (show j ≤ j + 1 by omega)
      exact ⟨finite_filtrationInterval ht h (fun j hj hj' ↦ hf i j ⟨hj, hj'⟩),
        flat_filtrationInterval ht h (fun j hj hj' ↦ hp i j ⟨hj, hj'⟩),
        rankAtStalk_filtrationInterval_eq_sum ht (hf i) (hp i) h p⟩
    · have := Subquotient.subsingleton_iff.mpr (ha i h)
      exact ⟨inferInstance, inferInstance, by simp [Set.Ico_eq_empty_of_le h]⟩
  have hfin i := (h i).1
  have hflat i := (h i).2.1
  rw [intersectionStep_def, intersectionStep_def,
    rankAtStalk_eq_of_equiv (simultaneousEquiv _ _ hl), rankAtStalk_pi]
  exact finsum_congr fun i ↦ (h i).2.2

end Submodule
