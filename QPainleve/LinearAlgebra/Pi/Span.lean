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

variable {ι S W : Type*} [Semiring S] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module S (M i)]

/-- Evaluation sends a generating set of the product to a generating
set in each coordinate. -/
theorem span_image_eval_eq_top_of_span_eq_top {A : Set (∀ i, M i)}
    (h : span S A = ⊤) (i : ι) : span S (Function.eval i '' A) = ⊤ :=
  span_image_eq_top_of_surjective h (LinearMap.proj_surjective (R := S) i)

/-- A map spanning a product spans each coordinate separately. -/
theorem span_range_eq_top_of_span_range_pi (f : ∀ i, W → M i)
    (h : span S (Set.range fun x i ↦ f i x) = ⊤) (i : ι) :
    span S (Set.range (f i)) = ⊤ := by
  have hi := span_image_eval_eq_top_of_span_eq_top h i
  rwa [← Set.range_comp] at hi

/-- Separate generation on a subset and its complement implies generation
of each coordinate, even when the joint map does not span the product. -/
theorem span_range_eq_top_of_span_range_pi_and_compl_eq_top
    (f : ∀ i, W → M i) (e : ι → Prop)
    (h₀ : span S (Set.range fun x (i : Subtype e) ↦ f i.val x) = ⊤)
    (h₁ : span S (Set.range fun x (i : {j // ¬e j}) ↦ f i.val x) = ⊤)
    (i : ι) : span S (Set.range (f i)) = ⊤ := by
  by_cases hi : e i
  · exact span_range_eq_top_of_span_range_pi (fun j : Subtype e ↦ f j.val) h₀ ⟨i, hi⟩
  · exact span_range_eq_top_of_span_range_pi (fun j : {j // ¬e j} ↦ f j.val) h₁ ⟨i, hi⟩

end Submodule
