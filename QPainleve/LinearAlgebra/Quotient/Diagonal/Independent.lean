/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic

/-! # Lifting principal parts independently from a generating family -/

public section

open LinearMap Module Function

namespace Submodule

variable {ι β R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommMonoid N] [Module R N] [Finite ι] (P : ι → Submodule R M)

/-- A finite family of quotients admits simultaneous lifts exactly when
each quotient admits representatives in all other denominators. -/
theorem surjective_pi_mkQ_iff_sup_eq_top :
    Surjective (LinearMap.pi fun i ↦ (P i).mkQ) ↔
      ∀ i, (⨅ j, ⨅ _ : j ≠ i, P j) ⊔ P i = ⊤ := by
  have ht : Surjective (LinearMap.pi fun _ : ι ↦ (⊤ : Submodule R M).mkQ) :=
    fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  rw [Subquotient.surjective_pi_mkQ_iff _ _ (fun _ ↦ le_top) ht,
    Subquotient.simultaneous_surjective_iff, Subquotient.independentLifts_iff]
  simp

/-- It suffices that each basis image of a surjection contributes to at
most one factor. No finite generation of the source is required. -/
theorem surjective_pi_mkQ_of_basis (b : Basis β R N) {f : N →ₗ[R] M} (hf : Surjective f)
    (h : ∀ k i, f (b k) ∈ P i ∨ ∀ j, j ≠ i → f (b k) ∈ P j) :
    Surjective (LinearMap.pi fun i ↦ (P i).mkQ) := by
  rw [surjective_pi_mkQ_iff_sup_eq_top]
  intro i
  rw [← comap_injective_of_surjective hf |>.eq_iff, comap_top,
    eq_top_iff_forall_basis_mem b]
  intro k
  rw [mem_comap]
  rcases h k i with hi | hj
  · exact mem_sup_right hi
  · exact mem_sup_left ((mem_iInf _).mpr fun j ↦ (mem_iInf _).mpr (hj j))

end Submodule
