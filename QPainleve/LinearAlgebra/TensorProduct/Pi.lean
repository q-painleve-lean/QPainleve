/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Extension of scalars across a finite product -/

public noncomputable section

open scoped TensorProduct

namespace TensorProduct

variable (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S] {ι : Type*} [Finite ι]
  (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Extending scalars to a possibly noncommutative algebra distributes over a
finite product of modules. Bijectivity is checked over the ground semiring. -/
def piRightBaseChange :
    S ⊗[R] (∀ i, M i) ≃ₗ[S] (∀ i, S ⊗[R] M i) := by
  let f : S ⊗[R] (∀ i, M i) →ₗ[S] ∀ i, S ⊗[R] M i :=
    LinearMap.pi (fun i ↦ (LinearMap.proj i).baseChange S)
  refine LinearEquiv.ofBijective f ?_
  classical
  let := Fintype.ofFinite ι
  have he : f.restrictScalars R = (piRight R R S M).toLinearMap := by
    ext a x i
    simp [f]
  change Function.Bijective (f.restrictScalars R)
  rw [he]
  exact (piRight R R S M).bijective

/-- Each component is the scalar extension of the corresponding projection. -/
@[simp] theorem piRightBaseChange_apply (x : S ⊗[R] (∀ i, M i)) (i : ι) :
    piRightBaseChange R S M x i = (LinearMap.proj i).baseChange S x := by rfl

@[simp] theorem piRightBaseChange_tmul (a : S) (x : ∀ i, M i) :
    piRightBaseChange R S M (a ⊗ₜ[R] x) = fun i ↦ a ⊗ₜ[R] x i := by rfl

end TensorProduct
