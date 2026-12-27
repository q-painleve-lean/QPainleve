/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.CentralBaseChange.Basic
public import QPainleve.LinearAlgebra.Dual.Transfer.Basic
public import QPainleve.LinearAlgebra.PerfectPairing.BaseChange

/-!
# Scalar extension of duals over a finite algebra with perfect trace

The module need only be finite projective over the ground ring.
-/

public noncomputable section

open Module TensorProduct

namespace LinearMap

variable {R S A M : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring A] [Algebra R A]
  [Algebra R S] [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

attribute [local instance low] TauCeti.CentralBaseChange.module

open TauCeti.Module.Dual TauCeti.CentralBaseChange

variable [Module.Finite R A] [Projective R A] [Module.Finite R M] [Projective R M]
  (h : ∃ t : A →ₗ[R] R, ((mul R A).compr₂ t).IsPerfPair)

include h in
/-- The canonical extension of algebra-linear functionals exhibits the dual as a
base change. The algebra and module are finite projective over the ground ring.
No flatness of the scalar extension or projectivity over the algebra is required. -/
theorem isBaseChange_mapHom_of_perfectTrace :
    IsBaseChange S (mapHom R S A M A) := by
  obtain ⟨t, htrace⟩ := h
  have ht : ((mul S (S ⊗[R] A)).compr₂ (Module.Dual.baseChange S t)).IsPerfPair := by
    rw [← baseChangePairing_mul_compr₂]
    infer_instance
  let e : S ⊗[R] Dual A M ≃ₗ[S] Dual (S ⊗[R] A) (S ⊗[R] M) :=
    (LinearEquiv.baseChange R S _ _ (dualTransferEquiv t)).trans
      (baseChangeEvaluationEquiv.trans (dualTransferEquiv (Module.Dual.baseChange S t)).symm)
  refine IsBaseChange.of_equiv (e.trans centralHomEquivDual.symm) fun f ↦ ?_
  apply centralHomEquivDual.injective
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  ext x
  rw [centralHomEquivDual_apply, mapHom_apply, TauCeti.CentralBaseChange.map_tmul]
  apply eq_of_forall_apply_mul_eq (Module.Dual.baseChange S t) ht.bijective_left.injective
  intro y
  rw [mul_comm _ y, mul_comm _ y]
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [add_mul, map_add, hy, hz]
  | tmul r a =>
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      apply_mul_dualTransferEquiv_symm_apply, TauCeti.CentralBaseChange.tmul_smul_tmul,
      baseChangeEvaluationEquiv_apply, baseChangeEvaluation_tmul, dualTransferEquiv_apply,
      Algebra.TensorProduct.tmul_mul_tmul, Module.Dual.baseChange_apply_tmul, map_smul, one_mul,
      smul_eq_mul, Algebra.smul_def]
    ac_rfl

/-- The canonical comparison for a perfect-trace algebra. -/
def dualBaseChangeOfPerfectTrace (S : Type*) [CommSemiring S] [Algebra R S] :
    S ⊗[R] Dual A M ≃ₗ[S] Dual (S ⊗[R] A) (S ⊗[R] M) :=
  (isBaseChange_mapHom_of_perfectTrace (S := S) (M := M) h).equiv.trans centralHomEquivDual

@[simp] theorem dualBaseChangeOfPerfectTrace_tmul (s u : S) (f : Dual A M) (x : M) :
    dualBaseChangeOfPerfectTrace h S (s ⊗ₜ[R] f) (u ⊗ₜ[R] x) = (s * u) ⊗ₜ[R] f x := by
  rw [dualBaseChangeOfPerfectTrace, LinearEquiv.trans_apply, IsBaseChange.equiv_tmul]
  rw [map_smul, LinearMap.smul_apply]
  rw [centralHomEquivDual_apply, mapHom_apply, TauCeti.CentralBaseChange.map_tmul]
  rw [TensorProduct.smul_tmul', smul_eq_mul]

end LinearMap
