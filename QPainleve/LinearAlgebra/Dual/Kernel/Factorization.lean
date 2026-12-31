/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.Kernel.BaseChange
public import Mathlib.LinearAlgebra.Contraction
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.Contraction

/-!
# Detecting factorization on solutions

Let the variables form a finite projective module and the equations
take values in a projective module. A map to an arbitrary module
vanishes on all solutions over all test algebras precisely when it
factors through the equations. It suffices to test the tautological
solution over the square-zero extension of the base by the cokernel
of the dual map. The projection to this cokernel recovers the tensor
obstruction even when the target has too few linear forms to separate points.
-/

public section

open Module TensorProduct TauCeti

universe u v

namespace LinearMap

variable {R : Type u} [CommRing R] {M : Type v} {N P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [Module.Finite R M] [Projective R M] [Projective R N]
    (d : M →ₗ[R] N) (a : M →ₗ[R] P)

local notation "C" => (Dual R M ⧸ range d.dualMap)

/-- Evaluation of a tensor on a solution factors through the dual cokernel.
This identity also applies when the coefficient module is not projective. -/
theorem dualTensorHom_baseChange_apply_of_mem_ker
    (S : Type*) [CommRing S] [Algebra R S] (x : ker (d.baseChange S))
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
    | add a b ha hb => rw [map_add, map_add, add_tmul, ha, hb]
    | tmul s m =>
      rw [baseChange_tmul, smulRight_apply, TauCeti.Module.Dual.baseChangeEvaluation_tmul,
        one_mul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]

private theorem rTensor_mkQ_eq_zero_of_forall_ker_baseChange_le
    (t : Dual R M ⊗[R] P)
    (h : ∀ (S : Type (max u v)) [CommRing S] [Algebra R S],
      ker (d.baseChange S) ≤ ker ((dualTensorHom R M P t).baseChange S)) :
    (range d.dualMap).mkQ.rTensor P t = 0 := by
  let S := TrivSqZeroExt R C
  let i := TrivSqZeroExt.inrHom R C
  let r := TrivSqZeroExt.sndHom R C
  have hr : r ∘ₗ i = id := rfl
  let x := (d.kerBaseChangeEquivLinearPoints S).symm i
  have hz := mem_ker.mp (h S x.property)
  rw [d.dualTensorHom_baseChange_apply_of_mem_ker S x t,
    show d.kerBaseChangeEquivLinearPoints S x = i from LinearEquiv.apply_symm_apply _ _] at hz
  apply_fun r.rTensor P at hz
  rwa [← comp_apply, ← rTensor_comp, hr, rTensor_id, id_apply, map_zero] at hz

/-- Factorization through the equations can be checked on solutions over
all test algebras. Neither target needs to be finitely generated. -/
theorem exists_comp_eq_iff_forall_ker_baseChange_le :
    (∃ b : N →ₗ[R] P, b ∘ₗ d = a) ↔
      ∀ (S : Type (max u v)) [CommRing S] [Algebra R S],
      ker (d.baseChange S) ≤ ker (a.baseChange S) := by
  constructor
  · rintro ⟨b, rfl⟩ S _ _
    rw [baseChange_comp]
    exact ker_le_ker_comp _ _
  · intro h
    obtain ⟨t, ht⟩ := (dualTensorHomEquiv R M P).surjective a
    rw [← LinearEquiv.coe_toLinearMap, toLinearMap_dualTensorHomEquiv] at ht
    subst a
    obtain ⟨u, hu⟩ := (rTensor_exact P d.dualMap.exact_map_mkQ_range
      (range d.dualMap).mkQ_surjective t).mp (d.rTensor_mkQ_eq_zero_of_forall_ker_baseChange_le t h)
    refine ⟨dualTensorHom R N P u, ?_⟩
    rw [← hu, ← comp_apply, dualTensorHom_comp_rTensor_dualMap, comp_apply, lcomp_apply']

/-- Two lifts agree on solutions over every algebra if and only if their
difference factors through the equations. -/
theorem exists_comp_eq_sub_iff_forall_mem_ker_baseChange_apply_eq (b : M →ₗ[R] P) :
    (∃ c : N →ₗ[R] P, c ∘ₗ d = a - b) ↔
      ∀ (S : Type (max u v)) [CommRing S] [Algebra R S] (x : ker (d.baseChange S)),
        a.baseChange S x.val = b.baseChange S x.val := by
  rw [exists_comp_eq_iff_forall_ker_baseChange_le]
  simp only [le_iff_mem_imp_mem, baseChange_sub, mem_ker, LinearMap.sub_apply,
    sub_eq_zero, Subtype.forall]

end LinearMap
