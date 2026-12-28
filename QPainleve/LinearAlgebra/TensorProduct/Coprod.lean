/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Disjoint images after tensoring

Distribute a tensor product over the source of a copairing to test
injectivity and disjointness of images.
-/

public section

open TensorProduct

namespace LinearMap

variable {R A B M : Type*}

section

variable [Semiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid M] [Module R M] (f : A →ₗ[R] M) (g : B →ₗ[R] M)

/-- Injectivity of a copairing implies that its two images are disjoint. -/
theorem disjoint_range_of_injective_coprod (h : Function.Injective (f.coprod g)) :
    Disjoint (range f) (range g) := by
  rw [Submodule.disjoint_def]
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  have H : (a, (0 : B)) = (0, b) := h (by simp [hb])
  simpa using congrArg (fun p ↦ f p.1) H

end

section

variable [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid M] [Module R M] (f : A →ₗ[R] M) (g : B →ₗ[R] M)
    (T : Type*) [AddCommMonoid T] [Module R T]

/-- Distribute the source of a tensor of a copairing. -/
theorem lTensor_coprod :
    (f.coprod g).lTensor T =
      ((f.lTensor T).coprod (g.lTensor T)) ∘ₗ (prodRight R R T A B).toLinearMap := by
  apply TensorProduct.ext'
  intro t x
  simp [tmul_add]

/-- Injectivity of the copairing can be tested after distributing the tensor product. -/
theorem injective_lTensor_coprod_iff :
    Function.Injective ((f.coprod g).lTensor T) ↔
      Function.Injective ((f.lTensor T).coprod (g.lTensor T)) := by
  rw [lTensor_coprod]
  exact ⟨fun h ↦ Function.Injective.of_comp_right h (prodRight R R T A B).surjective,
    fun h ↦ h.comp (prodRight R R T A B).injective⟩

end

end LinearMap
