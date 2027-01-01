/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.Algebra.Module.Projective

/-! # Separation of tensors by the dual of a projective module -/

public section

open scoped TensorProduct
open LinearMap

namespace TensorProduct

variable {R A M V : Type*} [CommSemiring R] [Semiring A] [Module R A] [IsScalarTower R A A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid V] [Module R V]

/-- Evaluation in each coordinate detects tensors in a direct sum. -/
theorem eq_zero_of_forall_lTensor_eval_eq_zero {ι : Type*} {x : V ⊗[R] (ι →₀ M)}
    (h : ∀ i, lTensor V (FunLike.evalLinearMap R (ι →₀ M) i) x = 0) : x = 0 := by
  classical
  apply (finsuppRight R R V M ι).injective
  ext i
  rw [finsuppRight_apply, h, map_zero, _root_.zero_apply]

/-- A tensor with a projective module over a larger ring is detected
by the linear forms over that ring. No flatness is required of the other
factor, and the projective module can have infinite rank. -/
theorem eq_zero_of_forall_lTensor_restrictScalars_eq_zero [Module.Projective A M]
    {x : V ⊗[R] M} (h : ∀ l : M →ₗ[A] A, lTensor V (l.restrictScalars R) x = 0) : x = 0 := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective A M)
  have he : lTensor V (s.restrictScalars R) x = 0 := by
    apply eq_zero_of_forall_lTensor_eval_eq_zero
    intro i
    rw [← lTensor_comp_apply]
    exact h ((FunLike.evalLinearMap A (M →₀ A) i).comp s)
  have hl := congrArg
    (lTensor V ((Finsupp.linearCombination A (_root_.id : M → M)).restrictScalars R)) he
  rw [← lTensor_comp_apply, ← restrictScalars_comp, hs, restrictScalars_id, lTensor_id,
    id_apply, map_zero] at hl
  exact hl

/-- If the scalar algebra is a direct sum over the base, it suffices
to test each coefficient of each linear form separately. -/
theorem eq_zero_of_forall_lTensor_coeff_eq_zero [Module.Projective A M]
    {ι B : Type*} [AddCommMonoid B] [Module R B] (e : A ≃ₗ[R] ι →₀ B)
    {x : V ⊗[R] M} (h : ∀ (l : M →ₗ[A] A) (i : ι),
      lTensor V (FunLike.evalLinearMap R (ι →₀ B) i ∘ₗ
        e.toLinearMap ∘ₗ l.restrictScalars R) x = 0) :
    x = 0 := by
  apply eq_zero_of_forall_lTensor_restrictScalars_eq_zero (A := A)
  intro l
  apply (e.lTensor V).injective
  rw [map_zero]
  apply eq_zero_of_forall_lTensor_eval_eq_zero
  intro i
  have hi := h l i
  rw [lTensor_comp_apply, lTensor_comp_apply] at hi
  exact hi

end TensorProduct
