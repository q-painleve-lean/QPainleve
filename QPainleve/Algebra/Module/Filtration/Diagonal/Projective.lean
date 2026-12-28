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

end Submodule
