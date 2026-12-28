/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic

/-! # Lifting principal parts independently from a generating family -/

public section

open LinearMap Function

namespace Submodule

variable {ι β R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Finite ι] (P : ι → Submodule R M)

/-- Simultaneous lifts exist when each member of a spanning family
contributes to at most one quotient. -/
theorem surjective_pi_mkQ_of_span_eq_top {x : β → M} (hx : span R (Set.range x) = ⊤)
    (h : ∀ k i, x k ∈ P i ∨ ∀ j, j ≠ i → x k ∈ P j) :
    Surjective (LinearMap.pi fun i ↦ (P i).mkQ) := by
  have ht : Surjective (LinearMap.pi fun _ : ι ↦ (⊤ : Submodule R M).mkQ) :=
    fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  rw [Subquotient.surjective_pi_mkQ_iff _ _ (fun _ ↦ le_top) ht,
    Subquotient.simultaneous_surjective_iff, Subquotient.independentLifts_iff]
  intro i
  simp only [iInf_top, top_inf_eq]
  rw [← hx, span_le]
  rintro _ ⟨k, rfl⟩
  rcases h k i with hi | hj
  · exact mem_sup_right hi
  · exact mem_sup_left ((mem_iInf _).mpr fun j ↦ (mem_iInf _).mpr (hj j))

end Submodule
