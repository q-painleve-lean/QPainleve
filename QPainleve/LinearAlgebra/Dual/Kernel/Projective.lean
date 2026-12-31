/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.Kernel.BaseChange

/-! # Base change of kernels with projective dual cokernel -/

public noncomputable section

open scoped TensorProduct
open Module TauCeti

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M] [Projective R N]
    (d : M →ₗ[R] N) [Projective R (Dual R M ⧸ range d.dualMap)]
    (S : Type*) [CommRing S] [Algebra R S]

/-- Projectivity of the dual cokernel suffices for formation of the
solution module to commute with arbitrary scalar extension. -/
def kerBaseChangeEquivOfProjectiveDualCoker :
    S ⊗[R] ker d ≃ₗ[S] ker (d.baseChange S) :=
  (LinearEquiv.baseChange R S _ _ (d.kerEquivDualCokerDualMap
    (Module.eval_apply_injective R))).trans
      (Module.Dual.baseChangeEvaluationEquiv.trans
        (d.kerBaseChangeEquivDualCokerDualMap S).symm)

local notation "e" => d.kerBaseChangeEquivOfProjectiveDualCoker S

@[simp] theorem kerBaseChangeEquivOfProjectiveDualCoker_tmul (s : S) (x : ker d) :
    e (s ⊗ₜ[R] x) = ⟨s ⊗ₜ[R] x.val, by rw [mem_ker, baseChange_tmul, mem_ker.mp x.prop,
      TensorProduct.tmul_zero]⟩ := by
  apply (d.kerBaseChangeEquivDualCokerDualMap S).injective
  rw [kerBaseChangeEquivOfProjectiveDualCoker, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.baseChange_tmul,
    Module.Dual.baseChangeEvaluationEquiv_apply]
  refine TensorProduct.AlgebraTensorModule.ext fun t y ↦ ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Module.Dual.baseChangeEvaluation_tmul, kerEquivDualCokerDualMap_apply_mk,
    kerBaseChangeEquivDualCokerDualMap_apply_tmul_mk, Module.Dual.baseChangeEvaluation_tmul,
    mul_comm s t]

@[simp] theorem kerBaseChangeEquivOfProjectiveDualCoker_symm_tmul (s : S) (x : ker d) :
    (e).symm ⟨s ⊗ₜ[R] x.val, by rw [mem_ker, baseChange_tmul, mem_ker.mp x.prop,
      TensorProduct.tmul_zero]⟩ = s ⊗ₜ[R] x :=
  (LinearEquiv.symm_apply_eq _).mpr (d.kerBaseChangeEquivOfProjectiveDualCoker_tmul S s x).symm

/-- The comparison is the scalar extension of the original inclusion. -/
@[simp] theorem subtype_comp_kerBaseChangeEquivOfProjectiveDualCoker :
    (ker (d.baseChange S)).subtype ∘ₗ (e).toLinearMap = (ker d).subtype.baseChange S := by
  refine TensorProduct.AlgebraTensorModule.ext fun s x ↦ ?_
  rw [comp_apply, LinearEquiv.coe_toLinearMap, kerBaseChangeEquivOfProjectiveDualCoker_tmul,
    baseChange_tmul]
  rfl

/-- Under the same hypothesis the extended kernel agrees with the
kernel of the extended map as submodules of the extended source. -/
theorem ker_baseChange_of_projective_dual_coker :
    ker (d.baseChange S) = (ker d).baseChange S := by
  have h := congrArg range (d.subtype_comp_kerBaseChangeEquivOfProjectiveDualCoker S)
  rwa [range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_subtype,
    range_baseChange, Submodule.range_subtype] at h

end LinearMap
