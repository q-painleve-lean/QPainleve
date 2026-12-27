/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.KernelLine.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The closed locus of normalized solutions

The equations for horizontal maps can be stacked into a linear map d.
This file treats the linear step of the isomorphism locus calculation.
Choose a coordinate detecting the closed-fiber kernel. Its value is
required to be a unit and is normalized to one. The equations left over
are the annihilator of the dual cokernel, without passing to a radical.
-/

public section

open LinearMap Module Submodule TauCeti

namespace LinearMap.KernelLine

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]
  [AddCommGroup N] [Module R N] [Module.Projective R N]
  (d : M →ₗ[R] N) (c : Dual R M)
  (hc : span R {(range d.dualMap).mkQ c} = ⊤)

local notation "I" => Module.annihilator R (Dual R M ⧸ range d.dualMap)

variable (S : Type*) [Ring S] [Algebra R S]

include hc in
/-- The normalized solution exists uniquely exactly over the closed subscheme
defined by the annihilator of the dual cokernel. -/
theorem existsUnique_normalized_iff :
    (∃! x : ker (d.rTensor S), tensorEquivDualHom R M S x.val c = 1) ↔
      I ≤ RingHom.ker (algebraMap R S) := by
  rw [d.existsUnique_ker_rTensor_iff c hc]
  simp only [IsMemLE.le_iff_mem_imp_mem, mem_ker, toSpanSingleton_apply, Algebra.smul_def, mul_one,
    RingHom.mem_ker]

include hc in
/-- Requiring the coordinate to be a unit gives the same equations before
normalization, also for nonreduced test algebras. -/
theorem exists_unit_coordinate_iff :
    (∃ x : ker (d.rTensor S), IsUnit (tensorEquivDualHom R M S x.val c)) ↔
      I ≤ RingHom.ker (algebraMap R S) := by
  constructor
  · rintro ⟨x, hx⟩ r hr
    apply hx.mul_right_cancel
    have h := Module.mem_annihilator.mp hr ((range d.dualMap).mkQ c)
    have he := congrArg (kerRTensorEquivHomDualCokernel S d x) h
    simpa [Algebra.smul_def, RingHom.mem_ker] using he
  · intro h
    obtain ⟨x, hx, _⟩ := (existsUnique_normalized_iff d c hc S).mpr h
    exact ⟨x, hx.symm ▸ isUnit_one⟩

include hc in
/-- The quotient algebra itself carries the universal normalized solution. -/
theorem existsUnique_universal_normalized :
    ∃! x : ker (d.rTensor (R ⧸ I)), tensorEquivDualHom R M (R ⧸ I) x.val c = 1 := by
  rw [existsUnique_normalized_iff d c hc, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]

omit [Projective R N] [Module.Finite R M] [Module.Projective R M] in
private theorem lTensor_mem {T : Type*} [AddCommGroup T] [Module R T] (f : S →ₗ[R] T)
    (x : ker (d.rTensor S)) : f.lTensor M x.val ∈ ker (d.rTensor T) := by
  rw [mem_ker, ← comp_apply, rTensor_comp_lTensor, ← lTensor_comp_rTensor,
    comp_apply, mem_ker.mp x.property, map_zero]

omit [Projective R N] in
/-- Pulling a normalized solution along any algebra map preserves both
the equations and the specified coordinate. -/
theorem normalized_map {T : Type*} [Ring T] [Algebra R T] (f : S →ₐ[R] T)
    (x : ker (d.rTensor S)) (hx : tensorEquivDualHom R M S x.val c = 1) :
    f.toLinearMap.lTensor M x.val ∈ ker (d.rTensor T) ∧
      tensorEquivDualHom R M T (f.toLinearMap.lTensor M x.val) c = 1 := by
  constructor
  · exact lTensor_mem d S _ x
  · rw [tensorEquivDualHom_lTensor, comp_apply, hx, AlgHom.toLinearMap_apply, map_one]

include hc in
/-- Once a normalized section exists, every solution is its multiple by its
coordinate, even over an algebra with nilpotents. -/
theorem eq_lTensor_mul_normalized (x : ker (d.rTensor S))
    (hx : tensorEquivDualHom R M S x.val c = 1) (y : ker (d.rTensor S)) :
    y.val = (Algebra.lmul R S (tensorEquivDualHom R M S y.val c)).lTensor M x.val := by
  let u := tensorEquivDualHom R M S y.val c
  let f : S →ₗ[R] S := Algebra.lmul R S u
  let z : ker (d.rTensor S) := ⟨_, lTensor_mem d S f x⟩
  suffices y = z from congrArg Subtype.val this
  apply d.injective_ker_rTensor_coordinate c hc
  change u = tensorEquivDualHom R M S (f.lTensor M x.val) c
  rw [tensorEquivDualHom_lTensor, comp_apply, hx]
  exact (mul_one u).symm

end LinearMap.KernelLine
