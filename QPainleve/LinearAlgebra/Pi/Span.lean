/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
import QPainleve.LinearAlgebra.Pi.Basic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Span.Pi

/-! # Spanning products coordinate by coordinate -/

public section

open LinearMap

namespace Submodule

section

variable {ι R : Type*} [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [Finite ι]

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

end

/-- If the combined map into a product spans the product over any scalar
semiring, every coordinate map spans its factor. -/
theorem span_range_of_span_range_pi {ι R S W : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid W] [Module R W] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Module S (M i)]
    {f : ∀ i, W →ₗ[R] M i} (h : span S (Set.range (LinearMap.pi f)) = ⊤) (i : ι) :
    span S (Set.range (f i)) = ⊤ := by
  classical
  have hs := span_image_eq_top_of_surjective h (LinearMap.proj_surjective (R := S) i)
  rwa [← Set.range_comp] at hs

end Submodule
