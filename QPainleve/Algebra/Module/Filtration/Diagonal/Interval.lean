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

The bounds are submodules over an ambient ring. Their grades are measured
over a coefficient ring. Increasing rows descend between the cuts, while
reversed rows need only satisfy the endpoint inclusion.
Only those indices where the second cut is strictly higher contribute.
Neither full intersection needs to be finite. Independent lifts suffice,
and follow from one surjective diagonal at the common refinement.
-/

public section

namespace Submodule

open Module Subquotient

variable {ι A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    {P : ι → ℤ → Submodule A M} {c l : ι → ℤ}
    (ha : ∀ i j, c i ≤ j → j < l i → P i (j + 1) ≤ P i j)
    (hr : ∀ i, l i ≤ c i → P i (c i) ≤ P i (l i))

variable [Finite ι] (hl : IndependentLifts (fun i ↦ P i (c i)) (fun i ↦ P i (l i)))

include ha hr hl

/-- Only the grades crossed in the increasing direction need be finite. -/
theorem finite_intersectionStep_subquotient {R : Type*} [Ring R] [SMul R A]
    [Module R M] [IsScalarTower R A M]
    (hf : ∀ i, ∀ j ∈ Set.Ico (c i) (l i), Module.Finite R
      ((P i j).Subquotient (P i (j + 1)))) :
    Module.Finite R ((intersectionStep P c).Subquotient (intersectionStep P l)) := by
  have h i : Module.Finite R ((P i (c i)).Subquotient (P i (l i))) := by
    rcases le_total (c i) (l i) with h | h
    · exact finite_filtrationInterval (ha i) h
        fun j hj hj' ↦ hf i j ⟨hj, hj'⟩
    · have := Subquotient.subsingleton_iff.mpr (hr i h)
      infer_instance
  rw [intersectionStep_def, intersectionStep_def]
  exact Module.Finite.equiv ((simultaneousEquiv _ _ hl).restrictScalars R).symm

/-- Projectivity of a simultaneous interval requires no finiteness of
individual grades or of the ambient module. -/
theorem projective_intersectionStep_subquotient {R : Type*} [Semiring R] [SMul R A]
    [Module R M] [IsScalarTower R A M]
    (hp : ∀ i, ∀ j ∈ Set.Ico (c i) (l i), Projective R
      ((P i j).Subquotient (P i (j + 1)))) :
    Projective R ((intersectionStep P c).Subquotient (intersectionStep P l)) := by
  have h i : Projective R ((P i (c i)).Subquotient (P i (l i))) := by
    rcases le_total (c i) (l i) with h | h
    · exact projective_filtrationInterval (ha i) h
        fun j hj hj' ↦ hp i j ⟨hj, hj'⟩
    · have := Subquotient.subsingleton_iff.mpr (hr i h)
      infer_instance
  rw [intersectionStep_def, intersectionStep_def]
  exact Projective.of_equiv ((simultaneousEquiv _ _ hl).restrictScalars R).symm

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
  have h i :
      Module.Finite R ((P i (c i)).Subquotient (P i (l i))) ∧
      Module.Flat R ((P i (c i)).Subquotient (P i (l i))) ∧
      rankAtStalk ((P i (c i)).Subquotient (P i (l i))) p =
        ∑ j : Set.Ico (c i) (l i), rankAtStalk ((P i j).Subquotient (P i (j + 1))) p := by
    rcases le_total (c i) (l i) with h | h
    · have ht := ha i
      exact ⟨finite_filtrationInterval ht h (fun j hj hj' ↦ hf i j ⟨hj, hj'⟩),
        flat_filtrationInterval ht h (fun j hj hj' ↦ hp i j ⟨hj, hj'⟩),
        rankAtStalk_filtrationInterval_eq_sum ht (hf i) (hp i) h p⟩
    · have := Subquotient.subsingleton_iff.mpr (hr i h)
      exact ⟨inferInstance, inferInstance, by simp [Set.Ico_eq_empty_of_le h]⟩
  have hfin i := (h i).1
  have hflat i := (h i).2.1
  rw [intersectionStep_def, intersectionStep_def,
    rankAtStalk_eq_of_equiv ((simultaneousEquiv _ _ hl).restrictScalars R), rankAtStalk_pi]
  exact finsum_congr fun i ↦ (h i).2.2

end Submodule
