/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Basic
public import TauCeti.LinearAlgebra.Dual.Transfer
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange

/-!
# Scalar extension of duals over a finite algebra with perfect trace

The module need only be finite projective over the ground ring.
-/

public noncomputable section

open Module TensorProduct

namespace Module.Dual

/-- Linear forms on an extension of a projective module lift across
any surjection of coefficient rings. -/
theorem baseChange_surjective_of_surjective {R S M : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [Projective R M]
    (hs : Function.Surjective (algebraMap R S)) :
    Function.Surjective (baseChange S (R := R) (V := M)) := by
  intro f
  obtain ⟨g, hg⟩ := projective_lifting_property (Algebra.linearMap R S)
    ((LinearMap.liftBaseChangeEquiv S).symm f) hs
  refine ⟨g, (LinearMap.liftBaseChangeEquiv S).symm.injective ?_⟩
  rw [← hg]
  ext x
  simp [Algebra.smul_def]

end Module.Dual

namespace LinearMap

/-- Extending a multiplication pairing extends its defining functional. -/
theorem baseChangePairing_mul_compr₂ {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (S : Type*) [CommSemiring S] [Algebra R S]
    (t : A →ₗ[R] R) :
    ((mul R A).compr₂ t).baseChangePairing S =
      (mul S (S ⊗[R] A)).compr₂ (Dual.baseChange S t) := by
  ext x y
  simp [Algebra.smul_def]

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
    S ⊗[R] Dual A M ≃ₗ[S] Dual (S ⊗[R] A) (S ⊗[R] M) := by
  have : ((mul S (S ⊗[R] A)).compr₂ (Module.Dual.baseChange S t)).IsPerfPair := by
    rw [← baseChangePairing_mul_compr₂]
    infer_instance
  exact (LinearEquiv.baseChange R S _ _ (dualTransferEquiv t)).trans
    (baseChangeEvaluationEquiv.trans (dualTransferEquiv (Module.Dual.baseChange S t)).symm)

theorem dualBaseChangeOfPerfectTrace_tmul (s u : S) (f : Dual A M) (x : M) :
    dualBaseChangeOfPerfectTrace t S (s ⊗ₜ[R] f) (u ⊗ₜ[R] x) = (s * u) ⊗ₜ[R] f x := by
  have ht : ((mul S (S ⊗[R] A)).compr₂ (Module.Dual.baseChange S t)).IsPerfPair := by
    rw [← baseChangePairing_mul_compr₂]
    infer_instance
  apply ht.bijective_right.injective
  ext a
  change Module.Dual.baseChange S t ((1 ⊗ₜ[R] a) * _) =
    Module.Dual.baseChange S t ((1 ⊗ₜ[R] a) * _)
  simp only [dualBaseChangeOfPerfectTrace, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    apply_mul_dualTransferEquiv_symm_apply, TauCeti.CentralBaseChange.tmul_smul_tmul,
    baseChangeEvaluationEquiv_apply, baseChangeEvaluation_tmul, dualTransferEquiv_apply,
    Algebra.TensorProduct.tmul_mul_tmul, Module.Dual.baseChange_apply_tmul, one_mul, map_smul,
    smul_eq_mul, Algebra.smul_def]
  exact mul_comm _ _

/-- The comparison does not depend on the choice of perfect trace. -/
theorem dualBaseChangeOfPerfectTrace_eq (u : A →ₗ[R] R) [((mul R A).compr₂ u).IsPerfPair] :
    dualBaseChangeOfPerfectTrace (M := M) t S = dualBaseChangeOfPerfectTrace u S := by
  apply LinearEquiv.toLinearMap_injective
  ext f x
  simp [dualBaseChangeOfPerfectTrace_tmul]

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
