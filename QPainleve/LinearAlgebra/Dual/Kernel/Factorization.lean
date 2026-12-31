/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.Kernel.BaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.Contraction

/-!
# Detecting factorization on solutions

Let the variables form a finite projective module and the equations
take values in a projective module. A map to an arbitrary module
vanishes on all solutions over all test algebras precisely when it
factors through the equations. The tautological solution over the
symmetric algebra detects each row of the map, even if the kernel over the ground ring is zero.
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

/-- Every row of a map vanishing on all solutions is a combination of the
equations. The target of the map can be arbitrary. -/
theorem range_dualMap_le_of_forall_ker_baseChange_le
    (h : ∀ (S : Type (max u v)) [CommRing S] [Algebra R S],
      ker (d.baseChange S) ≤ ker (a.baseChange S)) :
    range a.dualMap ≤ range d.dualMap := by
  let S := SymmetricAlgebra R C
  let i := SymmetricAlgebra.ι R C
  let x := (d.kerBaseChangeEquivLinearPoints S).symm i
  rintro _ ⟨φ, rfl⟩
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply SymmetricAlgebra.ι_injective R C
  change i (Submodule.Quotient.mk (φ.comp a)) = i 0
  rw [map_zero, ← one_mul (i _), ← baseChangeEvaluation_kerBaseChangeEquivLinearPoints_symm,
    ← Module.Dual.baseChangeEvaluation_one_tmul_baseChange, mem_ker.mp (h S x.property), map_zero]

private theorem rTensor_mkQ_eq_zero_of_forall_ker_baseChange_le
    (t : Dual R M ⊗[R] P)
    (h : ∀ (S : Type (max u v)) [CommRing S] [Algebra R S],
      ker (d.baseChange S) ≤ ker ((dualTensorHom R M P t).baseChange S)) :
    (range d.dualMap).mkQ.rTensor P t = 0 := by
  -- Project to degree one via the square-zero extension, as in SymmetricAlgebra.ι_injective.
  have split (Q : Type (max u v)) [AddCommGroup Q] [Module R Q] :
      ∃ r : SymmetricAlgebra R Q →ₗ[R] Q, r ∘ₗ SymmetricAlgebra.ι R Q = id := by
    let : Module Rᵐᵒᵖ Q := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
    have : IsCentralScalar R Q := ⟨fun _ _ ↦ rfl⟩
    refine ⟨(TrivSqZeroExt.sndHom R Q).comp
      (SymmetricAlgebra.lift (TrivSqZeroExt.inrHom R Q)).toLinearMap, ?_⟩
    ext
    simp
  obtain ⟨r, hr⟩ := split C
  let S := SymmetricAlgebra R C
  let i := SymmetricAlgebra.ι R C
  let x := (d.kerBaseChangeEquivLinearPoints S).symm i
  have he (u : Dual R M ⊗[R] P) :
      (dualTensorHom R M P u).baseChange S x.val =
        i.rTensor P ((range d.dualMap).mkQ.rTensor P u) := by
    induction u using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, baseChange_add, LinearMap.add_apply, hu, hv]
    | tmul φ p =>
      have hp : (φ.smulRight p).baseChange S =
          (Module.Dual.baseChange S φ).smulRight (1 ⊗ₜ[R] p) := by
        ext m
        simp [smul_tmul']
      rw [dualTensorHom_tmul_eq_smulRight, hp, smulRight_apply,
        ← Module.Dual.baseChangeEvaluation_one_tmul,
        baseChangeEvaluation_kerBaseChangeEquivLinearPoints_symm, one_mul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one, rTensor_tmul, rTensor_tmul]
      rfl
  have hz := (he t).symm.trans (mem_ker.mp (h S x.property))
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
