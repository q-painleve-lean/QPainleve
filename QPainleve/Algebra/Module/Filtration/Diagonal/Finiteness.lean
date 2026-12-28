/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.Algebra.Module.Filtration.Interval
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic
import Mathlib.RingTheory.Noetherian.Orzech

/-! # Finiteness of diagonal kernels and cokernels -/

public section

namespace Submodule

open Subquotient

variable {ι K M : Type*} [Ring K] [AddCommGroup M] [Module K M]
    {F : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (F i))
    (hf : ∀ i s, Module.Finite K ((F i s).Subquotient (F i (s + 1))))

include ha hf in
/-- Finite generation propagates to all tighter bounds. -/
theorem finite_filtrationDiagonal_of_le [Finite ι] {l c : ι → ℤ} (h : l ≤ c)
    (hs : Function.Surjective (filtrationDiagonal F l))
    (hl : IsNoetherian K (intersectionStep F l)) :
    Module.Finite K (intersectionStep F c) ∧
      Module.Finite K ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) := by
  have ht (i : ι) := finite_filtrationInterval (ha i) (hf i) (h i)
  rw [filtrationDiagonal_def] at hs ⊢
  exact ⟨Module.Finite.of_injective _ (inclusion_injective (antitone_intersectionStep F ha h)),
    finite_cokernel_pi_mkQ (fun i ↦ F i (l i)) (fun i ↦ F i (c i)) (fun i ↦ ha i (h i)) hs⟩

include ha in
/-- Moving to looser bounds preserves finite generation of the kernel.
No exhaustivity assumption is needed in this direction. -/
theorem finite_intersectionStep_of_le [Finite ι] {l c : ι → ℤ} (h : l ≤ c)
    (hn : ∀ i s, IsNoetherian K ((F i s).Subquotient (F i (s + 1))))
    (hc : Module.Finite K (intersectionStep F c)) :
    Module.Finite K (intersectionStep F l) := by
  rw [intersectionStep_def] at hc ⊢
  have ht (i : ι) := isNoetherian_filtrationInterval (ha i) (hn i) (h i)
  exact finite_iInf_of_subquotient (fun i ↦ F i (l i)) (fun i ↦ F i (c i))
    (fun i ↦ ha i (h i))

end Submodule
