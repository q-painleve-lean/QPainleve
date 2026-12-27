/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Basic
public import QPainleve.LinearAlgebra.Dual.Transfer.Basic
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
import QPainleve.LinearAlgebra.PerfectPairing.BaseChange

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

-- On the regular module the central action and ring multiplication agree propositionally.
private def centralHomEquivDual :
    (letI := TauCeti.CentralBaseChange.module R S A A
     S ⊗[R] M →ₗ[S ⊗[R] A] S ⊗[R] A) ≃ₗ[S] Dual (S ⊗[R] A) (S ⊗[R] M) := by
  have hm (r x : S ⊗[R] A) : TauCeti.CentralBaseChange.lsmul R S A A r x = r * x := by
    induction r using TensorProduct.inductionOn with
    | add r s hr hs => rw [map_add, LinearMap.add_apply, hr, hs, add_mul]
    | tmul s a =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, hx, hy, mul_add]
      | tmul u b =>
        rw [lsmul_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul']
        rfl
  exact {
    toFun := fun f ↦ by
      have hf : ∀ r x, f (r • x) = r * f x := by
        let := TauCeti.CentralBaseChange.module R S A A
        exact fun r x ↦ (f.map_smul r x).trans (hm _ _)
      exact { toFun := f, map_add' := f.map_add', map_smul' := hf }
    invFun := fun f ↦ by
      have hf (r : S ⊗[R] A) (x : S ⊗[R] M) :
          f (r • x) = TauCeti.CentralBaseChange.lsmul R S A A r (f x) :=
        (f.map_smul r x).trans (hm _ _).symm
      let := TauCeti.CentralBaseChange.module R S A A
      exact { toFun := f, map_add' := f.map_add', map_smul' := hf }
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private theorem centralHomEquivDual_apply
    (f : letI := TauCeti.CentralBaseChange.module R S A A
         S ⊗[R] M →ₗ[S ⊗[R] A] S ⊗[R] A) (x : S ⊗[R] M) :
    centralHomEquivDual f x = f x := (rfl)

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
