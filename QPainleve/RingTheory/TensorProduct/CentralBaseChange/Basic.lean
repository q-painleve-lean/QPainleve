/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Basic
public import TauCeti.Algebra.Module.Equiv.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Scalar multiplication and the regular module under central base change
-/

public noncomputable section

open Module TensorProduct

namespace TauCeti.CentralBaseChange

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

attribute [local instance low] TauCeti.CentralBaseChange.module

/-- A pure tensor annihilates the extended module whenever its second
factor annihilates the original module. -/
theorem tmul_mem_annihilator {L M : Type*} [Semiring L] [Algebra R L]
    [AddCommMonoid M] [Module R M] [Module L M] [IsScalarTower R L M]
    (s : S) {f : L} (hf : f ∈ Module.annihilator L M) :
    s ⊗ₜ[R] f ∈ Module.annihilator (S ⊗[R] L) (S ⊗[R] M) := by
  refine Module.mem_annihilator.mpr fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul t m => simp [Module.mem_annihilator.mp hf m]
  | add x y hx hy => rw [smul_add, hx, hy, zero_add]

/-- The central action on the extended regular module is multiplication. -/
@[simp] theorem lsmul_eq_mul {A : Type*} [Semiring A] [Algebra R A]
    (r x : S ⊗[R] A) : lsmul R S A A r x = r * x := by
  have he : lsmul R S A A = Algebra.lmul S (S ⊗[R] A) := by
    refine Algebra.TensorProduct.ext' fun s a ↦ AlgebraTensorModule.ext fun u b ↦ ?_
    change lsmul R S A A (s ⊗ₜ[R] a) (u ⊗ₜ[R] b) = (s ⊗ₜ[R] a) * (u ⊗ₜ[R] b)
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_smul_tmul s u a b
  rw [he]
  rfl

variable {A M : Type*} [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- View maps into the centrally extended regular module as linear forms
over the extended algebra. -/
def centralHomEquivDual :
    (letI := TauCeti.CentralBaseChange.module R S A A
     S ⊗[R] M →ₗ[S ⊗[R] A] S ⊗[R] A) ≃ₗ[S] Dual (S ⊗[R] A) (S ⊗[R] M) := by
  -- The source and target carry different module instances on the same type.
  refine @LinearEquiv.homCongrRight S _ _ _ _ _ _ _ _ _ (module R S A A) _ _ _ _ _ _ _ ?_
  exact @AddEquiv.toLinearEquiv _ _ _ _ _ _ (module R S A A) _ (AddEquiv.refl _)
    (fun r x ↦ lsmul_eq_mul r x)

@[simp] theorem centralHomEquivDual_apply
    (f : letI := TauCeti.CentralBaseChange.module R S A A
         S ⊗[R] M →ₗ[S ⊗[R] A] S ⊗[R] A) (x : S ⊗[R] M) :
    centralHomEquivDual f x = f x := by
  rw [centralHomEquivDual, LinearEquiv.homCongrRight_apply]
  rfl

@[simp] theorem centralHomEquivDual_symm_apply
    (g : Dual (S ⊗[R] A) (S ⊗[R] M)) (x : S ⊗[R] M) :
    centralHomEquivDual.symm g x = g x := by
  rw [← centralHomEquivDual_apply, LinearEquiv.apply_symm_apply]

end TauCeti.CentralBaseChange
