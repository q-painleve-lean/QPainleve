/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Group.Action.Pow
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Transport of submodules under scalar extension

Taking images in a scalar extension commutes with the action of a linear automorphism.
-/

public noncomputable section

open scoped Pointwise

/-- A semiconjugacy transports every integral translate to the corresponding
translate of the image. -/
theorem Submodule.map_zpow_smul_of_semiconj {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {z : M ≃ₗ[R] M} {w : N ≃ₗ[R] N} {f : M →ₗ[R] N} (hf : Function.Semiconj f z w)
    (k : ℤ) (L : Submodule R M) : (z ^ k • L).map f = w ^ k • L.map f :=
  (smul_map_restrictScalars_of_forall f (w ^ k) (z ^ k)
    (fun x ↦ (TauCeti.apply_zpow_smul (a := z) (b := w) (f := f) hf k x).symm) L).symm

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (S : Type*) [Semiring S] [Algebra R S]

/-- The submodule image in an arbitrary scalar extension commutes with linear
automorphisms, with no flatness assumption. -/
theorem Submodule.baseChange_linearEquiv_smul (F : M ≃ₗ[R] M) (L : Submodule R M) :
    (F • L).baseChange S = F.baseChange R S M M • L.baseChange S := by
  rw [Submodule.pointwise_smul_def, Submodule.baseChange_map]
  rfl
