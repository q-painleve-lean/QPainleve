/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic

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

end Submodule
