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

/-- Generation of a product by coordinatewise images can be checked
on each factor. No scalar action on the source sets is required. -/
theorem span_piMap_image_univ_pi_eq_iff {A : ι → Type*} {s : ∀ i, Set (A i)}
    (f : ∀ i, A i → M i) (h : ∀ i, 0 ∈ f i '' s i) (P : ∀ i, Submodule R (M i)) :
    span R (Pi.map f '' Set.pi Set.univ s) = pi Set.univ P ↔
      ∀ i, span R (f i '' s i) = P i := by
  classical
  rw [Set.piMap_image_univ_pi, span_pi_of_zero_mem h]
  refine ⟨fun he i ↦ ?_, fun he ↦ by simp only [he]⟩
  rw [← comap_single_pi P (Set.mem_univ i), ← he, comap_single_pi _ (Set.mem_univ i)]

end Submodule
