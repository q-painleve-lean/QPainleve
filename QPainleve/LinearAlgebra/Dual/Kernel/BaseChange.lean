/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.Kernel
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Solutions after base change via the cokernel of the dual map

For a map out of a finite projective module into a projective module,
one fixed cokernel represents the solutions after every scalar extension.
There is no rank condition and the target may have infinite rank.
-/

public noncomputable section

open scoped TensorProduct
open Module TauCeti

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M] [Projective R N]
    (d : M →ₗ[R] N) (S : Type*) [CommRing S] [Algebra R S]

local notation "C" => (Dual R M ⧸ range d.dualMap)

/-- The cokernel of the dual map commutes with arbitrary scalar extension.
Finite generation of the image suffices on the target side. -/
def cokerDualMapBaseChangeEquiv :
    S ⊗[R] C ≃ₗ[S] Dual S (S ⊗[R] M) ⧸ range (d.baseChange S).dualMap :=
  d.dualMap.cokernelBaseChangeEquiv.trans
    (Submodule.Quotient.equiv _ _ Module.Dual.baseChangeEvaluationEquiv (by
      rw [Module.Dual.baseChangeEvaluationEquiv_toLinearMap]
      exact d.map_range_baseChange_dualMap_eq_of_range_le (Submodule.fg_range d) le_rfl))

@[simp] theorem cokerDualMapBaseChangeEquiv_tmul_mk (s : S) (φ : Dual R M) :
    d.cokerDualMapBaseChangeEquiv S (s ⊗ₜ[R] Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (Module.Dual.baseChangeEvaluation (s ⊗ₜ[R] φ)) := by
  rw [cokerDualMapBaseChangeEquiv, LinearEquiv.trans_apply, cokernelBaseChangeEquiv_tmul,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap,
    Module.Dual.baseChangeEvaluationEquiv_apply]

@[simp] theorem cokerDualMapBaseChangeEquiv_symm_mk (s : S) (φ : Dual R M) :
    (d.cokerDualMapBaseChangeEquiv S).symm
        (Submodule.Quotient.mk (Module.Dual.baseChangeEvaluation (s ⊗ₜ[R] φ))) =
      s ⊗ₜ[R] Submodule.Quotient.mk φ :=
  (LinearEquiv.symm_apply_eq _).mpr (d.cokerDualMapBaseChangeEquiv_tmul_mk S s φ).symm

/-- A solution of the extended system acts by evaluation on the base
change of the original dual cokernel. -/
def kerBaseChangeEquivDualCokerDualMap :
    ker (d.baseChange S) ≃ₗ[S] Dual S (S ⊗[R] C) :=
  ((d.baseChange S).kerEquivDualCokerDualMap (Module.eval_apply_injective S)).trans
    (d.cokerDualMapBaseChangeEquiv S).dualMap

@[simp] theorem kerBaseChangeEquivDualCokerDualMap_apply_tmul_mk
    (x : ker (d.baseChange S)) (s : S) (φ : Dual R M) :
    d.kerBaseChangeEquivDualCokerDualMap S x (s ⊗ₜ[R] Submodule.Quotient.mk φ) =
      Module.Dual.baseChangeEvaluation (s ⊗ₜ[R] φ) x.val := by
  rw [kerBaseChangeEquivDualCokerDualMap, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    cokerDualMapBaseChangeEquiv_tmul_mk, kerEquivDualCokerDualMap_apply_mk]

section

variable {S} {T : Type*} [CommRing T] [Algebra R T]

/-- Coordinates commute with every change of the test algebra. -/
theorem kerBaseChangeEquivDualCokerDualMap_rTensor (f : S →ₐ[R] T)
    {x : ker (d.baseChange S)} {y : ker (d.baseChange T)}
    (h : y.val = f.toLinearMap.rTensor M x.val) (c : C) :
    d.kerBaseChangeEquivDualCokerDualMap T y (1 ⊗ₜ[R] c) =
      f (d.kerBaseChangeEquivDualCokerDualMap S x (1 ⊗ₜ[R] c)) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  simpa [h] using f.baseChangeEvaluation_rTensor ((1 : S) ⊗ₜ[R] φ) x.val

end

/-- Recovering a solution from a functional is characterized by its
values against the extended coordinate forms. -/
@[simp] theorem baseChangeEvaluation_kerBaseChangeEquivDualCokerDualMap_symm
    (g : Dual S (S ⊗[R] C)) (s : S) (φ : Dual R M) :
    Module.Dual.baseChangeEvaluation (s ⊗ₜ[R] φ)
      ((d.kerBaseChangeEquivDualCokerDualMap S).symm g).val =
        g (s ⊗ₜ[R] Submodule.Quotient.mk φ) := by
  rw [← kerBaseChangeEquivDualCokerDualMap_apply_tmul_mk, LinearEquiv.apply_symm_apply]

/-- A solution over `S` gives an `S`-valued point of the original dual cokernel. -/
def kerBaseChangeEquivLinearPoints :
    ker (d.baseChange S) ≃ₗ[S] (C →ₗ[R] S) :=
  (d.kerBaseChangeEquivDualCokerDualMap S).trans (liftBaseChangeEquiv S).symm

@[simp]
theorem kerBaseChangeEquivLinearPoints_apply_mk
    (x : ker (d.baseChange S)) (φ : Dual R M) :
    d.kerBaseChangeEquivLinearPoints S x (Submodule.Quotient.mk φ) =
      Module.Dual.baseChangeEvaluation ((1 : S) ⊗ₜ[R] φ) x.val :=
  d.kerBaseChangeEquivDualCokerDualMap_apply_tmul_mk S x 1 φ

/-- The linear point of a solution evaluates a class using its value on
the coefficient extension of that class. -/
theorem kerBaseChangeEquivLinearPoints_apply (x : ker (d.baseChange S)) (c : C) :
    d.kerBaseChangeEquivLinearPoints S x c =
      d.kerBaseChangeEquivDualCokerDualMap S x (1 ⊗ₜ[R] c) := by rfl

/-- The inverse sends a linear point to the solution with the prescribed
coordinates on all scalar multiples of the extended linear forms. -/
@[simp] theorem baseChangeEvaluation_kerBaseChangeEquivLinearPoints_symm
    (g : C →ₗ[R] S) (s : S) (φ : Dual R M) :
    Module.Dual.baseChangeEvaluation (s ⊗ₜ[R] φ)
      ((d.kerBaseChangeEquivLinearPoints S).symm g).val =
        s * g (Submodule.Quotient.mk φ) := by
  rw [← kerBaseChangeEquivDualCokerDualMap_apply_tmul_mk,
    ← show s • ((1 : S) ⊗ₜ[R] (Submodule.Quotient.mk φ : C)) =
      s ⊗ₜ[R] Submodule.Quotient.mk φ by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    map_smul, ← kerBaseChangeEquivLinearPoints_apply, LinearEquiv.apply_symm_apply, smul_eq_mul]

/-- Evaluation of a tensor on a solution factors through the dual cokernel.
This identity also applies when the coefficient module is not projective. -/
theorem dualTensorHom_baseChange_apply_of_mem_ker
    {P : Type*} [AddCommMonoid P] [Module R P] (x : ker (d.baseChange S))
    (t : Dual R M ⊗[R] P) :
    (dualTensorHom R M P t).baseChange S x.val =
      (d.kerBaseChangeEquivLinearPoints S x).rTensor P ((range d.dualMap).mkQ.rTensor P t) := by
  induction t using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, baseChange_add, LinearMap.add_apply, hy, hz]
  | tmul φ p =>
    rw [dualTensorHom_tmul_eq_smulRight, rTensor_tmul, rTensor_tmul,
      Submodule.mkQ_apply, kerBaseChangeEquivLinearPoints_apply_mk]
    generalize x.val = y
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, TensorProduct.add_tmul, ha, hb]
    | tmul s m =>
      rw [baseChange_tmul, smulRight_apply, TauCeti.Module.Dual.baseChangeEvaluation_tmul,
        one_mul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]

/-- The dimension of a solution space over a field can be computed
using the fibre of the original dual cokernel. -/
theorem finrank_ker_baseChange_eq_finrank_coker_dualMap
    (K : Type*) [Field K] [Algebra R K] :
    finrank K (ker (d.baseChange K)) = finrank K (K ⊗[R] C) := by
  rw [(d.kerBaseChangeEquivDualCokerDualMap K).finrank_eq, Subspace.dual_finrank_eq]

end LinearMap
