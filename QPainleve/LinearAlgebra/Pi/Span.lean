/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Span.Pi
import TauCeti.LinearAlgebra.Submodule.Pi.Coordinate

/-! # Spanning a finite product coordinate by coordinate -/

public section

open LinearMap

namespace Submodule

variable {ι R : Type*} [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Equality of product submodules is detected on the constrained coordinates. -/
theorem pi_eq_pi_iff {I : Set ι} {P Q : ∀ i, Submodule R (M i)} :
    pi I P = pi I Q ↔ ∀ i ∈ I, P i = Q i := by
  classical
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · rw [← comap_single_pi P hi, h, comap_single_pi Q hi]
  · ext x
    simp only [mem_pi]
    exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [h i hi]

variable [Finite ι]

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

/-- Generation of a finite product can be checked on each factor. -/
theorem span_pi_eq_pi_iff {A : ∀ i, Set (M i)} (h : ∀ i, 0 ∈ A i)
    (P : ∀ i, Submodule R (M i)) :
    span R (Set.pi Set.univ A) = pi Set.univ P ↔ ∀ i, span R (A i) = P i := by
  simp only [span_pi_of_zero_mem h, pi_eq_pi_iff, Set.mem_univ, forall_const]

end Submodule
