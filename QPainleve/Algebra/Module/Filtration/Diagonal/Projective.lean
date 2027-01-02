/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.Grade.Interval
import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Splitting

/-! # Projectivity at looser filtration cuts -/

public section

namespace Submodule

open Module Subquotient

section

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Finite ι]
    {F : ι → ℤ → Submodule R M} {l c : ι → ℤ}
    (ha : ∀ i j, l i ≤ j → j < c i → F i (j + 1) ≤ F i j) (h : l ≤ c)
    (hs : Function.Surjective (filtrationDiagonal F c))

include ha h hs

/-- Projectivity propagates independently of finite generation. -/
theorem projective_intersectionStep_of_surjective
    (hc : Projective R (intersectionStep F c))
    (hp : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Projective R
      ((F i j).Subquotient (F i (j + 1)))) :
    Projective R (intersectionStep F l) := by
  rw [filtrationDiagonal_def] at hs
  have ht (i : ι) := projective_filtrationInterval (F := F i)
    (ha i) (h i) (fun j hj hk ↦ hp i j ⟨hj, hk⟩)
  rw [intersectionStep_def] at hc ⊢
  have hl (i : ι) := filtrationInterval_le_of_steps (ha i) (h i)
  exact projective_iInf_of_surjective_restriction _ _ hl
    (surjective_restriction_of_surjective_pi_mkQ _ _ hl hs)

end

variable {ι A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    {P : ι → ℤ → Submodule A M} {c l : ι → ℤ}
    (ha : ∀ i j, c i ≤ j → j < l i → P i (j + 1) ≤ P i j)
    (hr : ∀ i, l i ≤ c i → P i (c i) ≤ P i (l i))

variable [Finite ι] (hl : IndependentLifts (fun i ↦ P i (c i)) (fun i ↦ P i (l i)))

include ha hr hl

/-- Projectivity of a simultaneous interval requires no finiteness of
individual grades or of the ambient module. -/
theorem projective_intersectionStep_subquotient {R : Type*} [Semiring R] [SMul R A]
    [Module R M] [IsScalarTower R A M]
    (hp : ∀ i, ∀ j ∈ Set.Ico (c i) (l i), Projective R
      ((P i j).Subquotient (P i (j + 1)))) :
    Projective R ((intersectionStep P c).Subquotient (intersectionStep P l)) := by
  have h i : Projective R ((P i (c i)).Subquotient (P i (l i))) :=
    filtrationInterval_cases (hr i)
      (fun h ↦ projective_filtrationInterval (ha i) h fun j hj hj' ↦ hp i j ⟨hj, hj'⟩)
      (fun _ _ ↦ inferInstance)
  rw [intersectionStep_def, intersectionStep_def]
  exact Projective.of_equiv ((simultaneousEquiv _ _ hl).restrictScalars R).symm

end Submodule
