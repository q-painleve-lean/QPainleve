/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Span.Pi

/-! # Spanning a finite product coordinate by coordinate -/

public section

open LinearMap

namespace Submodule

variable {ι R : Type*} [Finite ι] [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Products of sets containing zero span the product of their spans.
The sets need not be submodules for the ambient scalar action. -/
theorem span_pi_of_zero_mem {A : ∀ i, Set (M i)} (h : ∀ i, 0 ∈ A i) :
    span R (Set.pi Set.univ A) = pi Set.univ (fun i ↦ span R (A i)) := by
  classical
  refine le_antisymm (span_le.mpr fun x hx ↦ mem_pi.mpr fun i hi ↦ subset_span (hx i hi)) ?_
  intro x hx
  refine LinearMap.mem_span_of_forall_apply_mem_span
    (LinearMap.id : (∀ i, M i) →ₗ[R] _) Function.injective_id (S := A) ?_
    (fun i ↦ mem_pi.mp hx i (Set.mem_univ _))
  intro i v hv
  refine ⟨Pi.single i v, fun j _ ↦ ?_, rfl⟩
  by_cases hj : j = i
  · subst j
    simpa using hv
  · simpa [hj] using h j

/-- A span splits as a product exactly when it contains every tuple
formed by choosing each coordinate from a separate generator. -/
theorem span_eq_pi_map_proj_iff {A : Set (∀ i, M i)} (h : (0 : ∀ i, M i) ∈ A) :
    span R A = pi Set.univ (fun i ↦ (span R A).map (proj i)) ↔
      ∀ x : ∀ i, M i, (∀ i, ∃ y ∈ A, y i = x i) → x ∈ span R A := by
  let B i := (proj i : (∀ i, M i) →ₗ[R] M i) '' A
  have he : pi Set.univ (fun i ↦ (span R A).map (proj i)) = span R (Set.pi Set.univ B) := by
    rw [span_pi_of_zero_mem (A := B) (fun i ↦ ⟨0, h, rfl⟩)]
    simp only [map_span, B]
  rw [he, le_antisymm_iff, and_iff_right (span_mono (show A ⊆ Set.pi Set.univ B from
    fun y hy i _ ↦ ⟨y, hy, rfl⟩)), span_le]
  exact ⟨fun hs x hx ↦ hs (fun i _ ↦ hx i), fun hs x hx ↦ hs x fun i ↦ hx i (Set.mem_univ _)⟩

end Submodule
