/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Interpolation.SimplePole.Sections
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Interpolation by the inverse gauge matrix

The rows of an invertible matrix cut out the incidence hyperplanes. Conjugating
the diagonal of nodes by the matrix of rows determines the polar coefficient.
-/

public noncomputable section

open Matrix LinearMap
open scoped Matrix

namespace QPainleve.SimplePole

section Rows

variable {R I J : Type*} [CommSemiring R] [Fintype J] (C : Matrix I J R)

/-- The kernel of the equation in row `i`. -/
def rowKernel (i : I) : Submodule R (J → R) :=
  LinearMap.ker (LinearMap.proj i ∘ₗ C.mulVecLin)

/-- A row equation is the kernel of projection composed with matrix multiplication. -/
theorem rowKernel_def (i : I) :
    rowKernel C i = LinearMap.ker (LinearMap.proj i ∘ₗ C.mulVecLin) := (rfl)

@[simp] theorem mem_rowKernel_iff (i : I) (v : J → R) :
    v ∈ rowKernel C i ↔ (C *ᵥ v) i = 0 := Iff.rfl

/-- The common intersection consists precisely of vectors killed by the matrix. -/
theorem iInf_rowKernel : (⨅ i, rowKernel C i) = LinearMap.ker C.mulVecLin := by
  ext v
  simp [funext_iff]

end Rows

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (C : Matrix I I R) (z : I → R)

/-- The operator acting on each one-dimensional quotient by its node. -/
def nodeMatrix : Matrix I I R := C⁻¹ * diagonal z * C

/-- The node operator is the diagonal node matrix conjugated by the defining rows. -/
theorem nodeMatrix_def : nodeMatrix C z = C⁻¹ * diagonal z * C := (rfl)

/-- With an invertible frame the node operator is the conjugate used by
`Matrix.GeneralLinearGroup.forall_mulVec_rightFactorGauge_mulVec_apply_eq_zero_iff`. -/
theorem nodeMatrix_gl (V : GL I R) (a : I → R) :
    nodeMatrix V.val a = V⁻¹.val * diagonal a * V.val := by
  rw [nodeMatrix_def, Matrix.coe_units_inv]

variable {C} (hC : IsUnit C.det)
include hC

/-- The rows of `C` are left eigenvectors with prescribed eigenvalues. -/
theorem mul_nodeMatrix : C * nodeMatrix C z = diagonal z * C := by
  rw [nodeMatrix_def, ← Matrix.mul_assoc, C.mul_nonsing_inv_cancel_left _ hC]

/-- The prescribed action on the quotients determines the matrix uniquely. -/
theorem eq_nodeMatrix_iff (A : Matrix I I R) :
    A = nodeMatrix C z ↔ C * A = diagonal z * C := by
  rw [← mul_nodeMatrix z hC]
  exact (IsUnit.mul_right_inj (C.isUnit_iff_isUnit_det.mpr hC)).symm

/-- For every constant term, the negative of the node operator applied to it
is the unique polar term satisfying all the incidence conditions. For unit nodes over a field
this is the interpolation in
`Matrix.GeneralLinearGroup.forall_mulVec_rightFactorGauge_mulVec_apply_eq_zero_iff`. -/
theorem mem_sections_rowKernel_iff (p : (I → R) × (I → R)) :
    p ∈ sections (rowKernel C) z ↔ p.2 = -(nodeMatrix C z *ᵥ p.1) := by
  have h := Matrix.mulVec_injective_of_isUnit (C.isUnit_iff_isUnit_det.mpr hC)
  rw [mem_sections_iff, ← h.eq_iff, mulVec_neg, mulVec_mulVec, mul_nodeMatrix z hC,
    ← mulVec_mulVec]
  simp only [mem_rowKernel_iff, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, funext_iff, Pi.neg_apply, mulVec_diagonal, add_eq_zero_iff_neg_eq, eq_comm]

/-- Evaluation at infinity is a linear equivalence, also over a nonreduced base. -/
def atInfinityEquiv :
    sections (rowKernel C) z ≃ₗ[R] (I → R) where
  __ := atInfinity (rowKernel C) z
  invFun v := ⟨(v, -(nodeMatrix C z *ᵥ v)), (mem_sections_rowKernel_iff z hC _).mpr rfl⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext (atInfinity_apply _ _ p) ?_)
    change -(nodeMatrix C z *ᵥ atInfinity _ _ p) = p.val.2
    rw [atInfinity_apply, ← (mem_sections_rowKernel_iff z hC _).mp p.property]
  right_inv v := atInfinity_apply _ _ _

@[simp] theorem atInfinityEquiv_toLinearMap :
    (atInfinityEquiv z hC).toLinearMap = atInfinity (rowKernel C) z := (rfl)

@[simp] theorem atInfinityEquiv_apply (p : sections (rowKernel C) z) :
    atInfinityEquiv z hC p = p.val.1 := atInfinity_apply _ _ p

/-- The interpolating section with prescribed value at infinity. -/
@[simp] theorem atInfinityEquiv_symm_apply (v : I → R) :
    ((atInfinityEquiv z hC).symm v).val = (v, -(nodeMatrix C z *ᵥ v)) := by rfl

/-- A unit determinant suffices for interpolation over every commutative ring. -/
theorem bijective_atInfinity_rowKernel :
    Function.Bijective (atInfinity (rowKernel C) z) :=
  (atInfinityEquiv z hC).bijective

/-- The interpolation matrix depends only on the kernels of the rows. -/
theorem nodeMatrix_eq_of_rowKernel_eq {B : Matrix I I R} (hB : IsUnit B.det)
    (h : rowKernel C = rowKernel B) : nodeMatrix C z = nodeMatrix B z := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  have he := (mem_sections_rowKernel_iff z hC (v, -(nodeMatrix C z *ᵥ v))).mpr rfl
  rw [h] at he
  exact neg_injective ((mem_sections_rowKernel_iff z hB _).mp he)

omit hC in
/-- Independently changing the units used to write the row equations
does not change the interpolating operator. -/
theorem nodeMatrix_diagonal_mul (a : I → R) (ha : ∀ i, IsUnit (a i)) :
    nodeMatrix (diagonal a * C) z = nodeMatrix C z := by
  have hu : IsUnit (diagonal a).det :=
    Matrix.isUnit_det_diagonal_iff.mpr ha
  rw [nodeMatrix_def, nodeMatrix_def, Matrix.mul_inv_rev,
    Matrix.mul_assoc _ (diagonal z),
    ← Matrix.mul_assoc (diagonal z), (Matrix.commute_diagonal _ _).eq,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu, Matrix.mul_assoc]

/-- The trace of the operator is the sum of the nodes. -/
@[simp] theorem trace_nodeMatrix : (nodeMatrix C z).trace = ∑ i, z i := by
  rw [nodeMatrix_def, Matrix.trace_conj' (C.isUnit_iff_isUnit_det.mpr hC),
    Matrix.trace_diagonal]

/-- The determinant of the operator is the product of the nodes. -/
@[simp] theorem det_nodeMatrix : (nodeMatrix C z).det = ∏ i, z i := by
  rw [nodeMatrix_def, Matrix.det_conj' (C.isUnit_iff_isUnit_det.mpr hC), Matrix.det_diagonal]

omit hC in
/-- Over an Artinian ring the joint vanishing test on rows detects invertibility.
The field case is `Matrix.isUnit_iff_iInf_eq_bot_of_mulVec_apply_eq_zero`. -/
theorem iInf_rowKernel_eq_bot_iff [IsArtinianRing R] :
    (⨅ i, rowKernel C i) = ⊥ ↔ IsUnit C.det := by
  rw [iInf_rowKernel, LinearMap.ker_eq_bot, Matrix.coe_mulVecLin,
    Matrix.mulVec_injective_iff, Matrix.linearIndependent_col_iff_isUnit, C.isUnit_iff_isUnit_det]

omit hC [DecidableEq I] in
/-- The common chart criterion for a square matrix of equations. This extends
`Matrix.forall_existsUnique_sub_inv_smul_mem_iff_iInf_eq_bot` to Artinian rings. -/
theorem bijective_atInfinity_rowKernel_iff [IsArtinianRing R] :
    Function.Bijective (atInfinity (rowKernel C) z) ↔ (⨅ i, rowKernel C i) = ⊥ := by
  refine ⟨fun h ↦ (injective_atInfinity_iff _ _).mp h.1, fun h ↦ ?_⟩
  classical
  exact bijective_atInfinity_rowKernel z (iInf_rowKernel_eq_bot_iff.mp h)

end QPainleve.SimplePole
