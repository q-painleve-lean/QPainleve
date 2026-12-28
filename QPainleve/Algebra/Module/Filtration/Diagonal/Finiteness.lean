/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.Grade.Interval

/-! # Finiteness of diagonal kernels and cokernels -/

public section

namespace Submodule

open Subquotient

section

variable {ι K M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]
    {F : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (F i))

include ha in
/-- A Noetherian reference intersection has finitely generated tighter intersections. -/
theorem finite_intersectionStep_of_ge {l c : ι → ℤ} (h : l ≤ c)
    [IsNoetherian K (intersectionStep F l)] : Module.Finite K (intersectionStep F c) :=
  Module.Finite.of_injective _ (inclusion_injective (antitone_intersectionStep F ha h))

end

section

variable {ι K M : Type*} [Ring K] [AddCommGroup M] [Module K M]
    {F : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (F i))

include ha in
/-- Finite cokernel propagates to tighter bounds with finite coordinate intervals. -/
theorem finite_cokernel_filtrationDiagonal_of_le [Finite ι] {l c : ι → ℤ} (h : l ≤ c)
    (ht : ∀ i, Module.Finite K ((F i (l i)).Subquotient (F i (c i))))
    (hq : Module.Finite K ((∀ i, M ⧸ F i (l i)) ⧸ LinearMap.range (filtrationDiagonal F l))) :
    Module.Finite K ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) := by
  rw [filtrationDiagonal_def] at hq ⊢
  exact finite_cokernel_pi_mkQ (fun i ↦ F i (l i)) (fun i ↦ F i (c i)) (fun i ↦ ha i (h i)) hq

include ha in
/-- Moving to looser bounds preserves finite generation of the kernel
when the comparison intervals are Noetherian. -/
theorem finite_intersectionStep_of_le [Finite ι] {l c : ι → ℤ} (h : l ≤ c)
    (hn : ∀ i, IsNoetherian K ((F i (l i)).Subquotient (F i (c i))))
    (hc : Module.Finite K (intersectionStep F c)) :
    Module.Finite K (intersectionStep F l) := by
  rw [intersectionStep_def] at hc ⊢
  apply finite_iInf_of_subquotient (fun i ↦ F i (l i)) (fun i ↦ F i (c i))
  rwa [inf_eq_right.mpr (iInf_mono (fun i ↦ ha i (h i)))]

end

section

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Finite ι]
    {F : ι → ℤ → Submodule R M} {l c : ι → ℤ}
    (ha : ∀ i j, l i ≤ j → j < c i → F i (j + 1) ≤ F i j) (h : l ≤ c)
    (hs : Function.Surjective (filtrationDiagonal F c))

include ha h hs

/-- A finite intersection remains finite after adjoining a finite band
of finite grades, even over a non-Noetherian ring. -/
theorem finite_intersectionStep_of_surjective
    (hc : Module.Finite R (intersectionStep F c))
    (hf : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Module.Finite R
      ((F i j).Subquotient (F i (j + 1)))) :
    Module.Finite R (intersectionStep F l) := by
  rw [filtrationDiagonal_def] at hs
  have ht (i : ι) := finite_filtrationInterval_of_steps (R := R)
    (ha i) (h i) (fun j hj hk ↦ hf i j ⟨hj, hk⟩)
  rw [intersectionStep_def] at hc ⊢
  have hl (i : ι) := filtrationInterval_le_of_steps (ha i) (h i)
  exact finite_iInf_of_surjective_restriction _ _ hl
    (surjective_restriction_of_surjective_pi_mkQ _ _ hl hs)

end

end Submodule
