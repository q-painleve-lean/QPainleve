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

include hr in
private theorem interval_row_property (i : ι) {T : Prop}
    (inc : c i ≤ l i → T)
    (rev : l i ≤ c i → Subsingleton ((P i (c i)).Subquotient (P i (l i))) → T) : T := by
  rcases le_total (c i) (l i) with h | h
  · exact inc h
  · exact rev h (Subquotient.subsingleton_iff.mpr (hr i h))

include ha hr in
private theorem finite_interval_row {R : Type*} [Ring R] [SMul R A]
    [Module R M] [IsScalarTower R A M]
    (hf : ∀ i, ∀ j ∈ Set.Ico (c i) (l i), Module.Finite R
      ((P i j).Subquotient (P i (j + 1)))) (i : ι) :
    Module.Finite R ((P i (c i)).Subquotient (P i (l i))) :=
  interval_row_property hr i
    (fun h ↦ finite_filtrationInterval (ha i) h fun j hj hj' ↦ hf i j ⟨hj, hj'⟩)
    (fun _ _ ↦ inferInstance)

variable [Finite ι] (hl : IndependentLifts (fun i ↦ P i (c i)) (fun i ↦ P i (l i)))

include ha hr hl

/-- Only the grades crossed in the increasing direction need be finite. -/
theorem finite_intersectionStep_subquotient {R : Type*} [Ring R] [SMul R A]
    [Module R M] [IsScalarTower R A M]
    (hf : ∀ i, ∀ j ∈ Set.Ico (c i) (l i), Module.Finite R
      ((P i j).Subquotient (P i (j + 1)))) :
    Module.Finite R ((intersectionStep P c).Subquotient (intersectionStep P l)) := by
  have h := finite_interval_row ha hr hf
  rw [intersectionStep_def, intersectionStep_def]
  exact Module.Finite.equiv ((simultaneousEquiv _ _ hl).restrictScalars R).symm

/-- Projectivity of a simultaneous interval requires no finiteness of
individual grades or of the ambient module. -/
theorem projective_intersectionStep_subquotient {R : Type*} [Semiring R] [SMul R A]
    [Module R M] [IsScalarTower R A M]
    (hp : ∀ i, ∀ j ∈ Set.Ico (c i) (l i), Projective R
      ((P i j).Subquotient (P i (j + 1)))) :
    Projective R ((intersectionStep P c).Subquotient (intersectionStep P l)) := by
  have h i : Projective R ((P i (c i)).Subquotient (P i (l i))) :=
    interval_row_property hr i
      (fun h ↦ projective_filtrationInterval (ha i) h fun j hj hj' ↦ hp i j ⟨hj, hj'⟩)
      (fun _ _ ↦ inferInstance)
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
  have hfin := finite_interval_row ha hr hf
  have hflat i : Module.Flat R ((P i (c i)).Subquotient (P i (l i))) :=
    interval_row_property hr i
      (fun h ↦ flat_filtrationInterval (ha i) h fun j hj hj' ↦ hp i j ⟨hj, hj'⟩)
      (fun _ _ ↦ inferInstance)
  rw [intersectionStep_def, intersectionStep_def,
    rankAtStalk_eq_of_equiv ((simultaneousEquiv _ _ hl).restrictScalars R), rankAtStalk_pi]
  refine finsum_congr fun i ↦ interval_row_property hr i
    (fun h ↦ rankAtStalk_filtrationInterval_eq_sum (ha i) (hf i) (hp i) h p) ?_
  intro h _
  simp [Set.Ico_eq_empty_of_le h]

end Submodule
