/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Basic
public import TauCeti.LinearAlgebra.Dual.Transfer
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
import TauCeti.Algebra.Algebra.Frobenius.Coalgebra.Transport

/-!
# Scalar extension of duals over a finite algebra with perfect trace

The module need only be finite projective over the ground ring.
-/

public noncomputable section

open Module TensorProduct

namespace LinearMap

variable {R S A M : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring A] [Algebra R A]
  [Algebra R S] [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [Module.Finite R A] [Projective R A] [Module.Finite R M] [Projective R M]
  (t : A →ₗ[R] R) [((mul R A).compr₂ t).IsPerfPair]

attribute [local instance low] TauCeti.CentralBaseChange.module

open TauCeti.Module.Dual

/-- Duality over a finite projective algebra with perfect trace commutes with
arbitrary base change on modules finite projective over the ground ring.
No projectivity over the algebra is required. -/
def dualBaseChangeOfPerfectTrace (S : Type*) [CommSemiring S] [Algebra R S] :
    S ⊗[R] Dual A M ≃ₗ[S] Dual (S ⊗[R] A) (S ⊗[R] M) :=
  (LinearEquiv.baseChange R S _ _ (dualTransferEquiv t)).trans
    (baseChangeEvaluationEquiv.trans (dualTransferEquiv (Module.Dual.baseChange S t)).symm)

@[simp] theorem dualBaseChangeOfPerfectTrace_tmul (s u : S) (f : Dual A M) (x : M) :
    dualBaseChangeOfPerfectTrace t S (s ⊗ₜ[R] f) (u ⊗ₜ[R] x) = (s * u) ⊗ₜ[R] f x := by
  have ht := isPerfPair_mul_compr₂_dualBaseChange S t
  apply eq_of_forall_apply_mul_eq (Module.Dual.baseChange S t) ht.bijective_left.injective
  intro y
  rw [mul_comm _ y, mul_comm _ y]
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [add_mul, map_add, hy, hz]
  | tmul r a =>
    simp only [dualBaseChangeOfPerfectTrace, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      apply_mul_dualTransferEquiv_symm_apply, TauCeti.CentralBaseChange.tmul_smul_tmul,
      baseChangeEvaluationEquiv_apply, baseChangeEvaluation_tmul, dualTransferEquiv_apply,
      Algebra.TensorProduct.tmul_mul_tmul, Module.Dual.baseChange_apply_tmul, map_smul,
      smul_eq_mul, Algebra.smul_def]
    ac_rfl

/-- The comparison does not depend on the choice of perfect trace. -/
theorem dualBaseChangeOfPerfectTrace_eq (u : A →ₗ[R] R) [((mul R A).compr₂ u).IsPerfPair] :
    dualBaseChangeOfPerfectTrace (M := M) t S = dualBaseChangeOfPerfectTrace u S := by
  apply LinearEquiv.toLinearMap_injective
  ext f x
  simp

omit [Module.Finite R A] [Projective R A] [((mul R A).compr₂ t).IsPerfPair] in
/-- The algebra dual is finite projective over the ground ring even when
the module is not projective over the algebra. -/
theorem finite_projective_dual_of_perfectTrace
    (h : ∃ t : A →ₗ[R] R, ((mul R A).compr₂ t).IsPerfPair) :
    Module.Finite R (Dual A M) ∧ Projective R (Dual A M) := by
  obtain ⟨φ, hφ⟩ := h
  let e := (dualTransferEquiv (M := M) φ).symm
  exact ⟨Module.Finite.equiv e, Projective.of_equiv e⟩

end LinearMap
