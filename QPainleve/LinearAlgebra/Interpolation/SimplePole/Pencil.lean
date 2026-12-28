/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Interpolation.SimplePole.Operator
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
public import TauCeti.LinearAlgebra.Matrix.Polynomial.GaugeShift.Basic

/-!
# The matrix pencil of interpolating sections

At homogeneous coordinates `[x : y]` the columns of `x I - y D` give the
interpolating sections in the corresponding trivialization. The affine
inverse gauge is obtained at `[1 : 1/x]`.
-/

public noncomputable section

open Matrix
open scoped Matrix

namespace QPainleve.SimplePole

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (C : Matrix I I R) (z : I → R) (x y : R)

/-- The homogeneous pencil of the simple pole interpolation problem. -/
def pencil : Matrix I I R := x • 1 - y • nodeMatrix C z

/-- The pencil is the linear combination of the identity and the node operator. -/
theorem pencil_def : pencil C z x y = x • 1 - y • nodeMatrix C z := (rfl)

/-- At inverse coordinate `t` the pencil is the inverse of the time gauge. -/
theorem pencil_one (t : R) :
    pencil C z 1 t = 1 - t • nodeMatrix C z := by simp [pencil_def]

/-- Over fields the dehomogenized pencil is the right factor gauge of the node operator. -/
theorem pencil_eq_rightFactorGauge {K : Type*} [Field K]
    (B : Matrix I I K) (a : I → K) (t : K) :
    pencil B a 1 t⁻¹ = Matrix.rightFactorGauge t (nodeMatrix B a) := by
  rw [pencil_one, Matrix.rightFactorGauge_def]

/-- The frame is normalized to the identity at infinity. -/
@[simp] theorem pencil_one_zero : pencil C z 1 0 = 1 := by simp [pencil_one]

/-- Dehomogenizing the interpolating frame away from zero. -/
theorem smul_frame (x : Rˣ) :
    (x : R) • pencil C z 1 ((x⁻¹ : Rˣ) : R) = pencil C z (x : R) 1 := by
  rw [pencil_one, smul_sub, smul_smul, Units.mul_inv, pencil_def, one_smul]

variable {C} (hC : IsUnit C.det)
include hC

/-- Evaluation of the unique section specified by a value at infinity. -/
theorem pencil_mulVec (v : I → R) :
    pencil C z x y *ᵥ v = x • v + y • ((atInfinityEquiv z hC).symm v).val.2 := by
  rw [atInfinityEquiv_symm_apply, pencil_def, sub_mulVec, smul_mulVec, smul_mulVec,
    one_mulVec, sub_eq_add_neg, smul_neg]

/-- In coordinates given by the defining rows the pencil is diagonal. -/
theorem mul_pencil :
    C * pencil C z x y = diagonal (fun i ↦ x - y * z i) * C := by
  rw [pencil_def, mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, mul_nodeMatrix z hC]
  have hh : diagonal (fun i ↦ x - y * z i) = x • (1 : Matrix I I R) - y • diagonal z := by
    rw [Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_smul, ← Matrix.diagonal_sub]
    rfl
  rw [hh, sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]

/-- The incidence at a node holds for every column combination. -/
theorem pencil_mem_rowKernel (i : I) (v : I → R) :
    pencil C z (z i) 1 *ᵥ v ∈ rowKernel C i := by
  rw [mem_rowKernel_iff, mulVec_mulVec, mul_pencil z _ _ hC, ← mulVec_mulVec,
    mulVec_diagonal]
  simp

/-- The diagonalizing equations also characterize the pencil. -/
theorem pencil_eq_nodeMatrix :
    pencil C z x y = nodeMatrix C (fun i ↦ x - y * z i) :=
  (eq_nodeMatrix_iff _ hC _).mpr (mul_pencil z x y hC)

/-- Determinant of the pencil, with no restriction on coincidences of nodes. -/
@[simp] theorem det_pencil :
    (pencil C z x y).det = ∏ i, (x - y * z i) := by
  rw [pencil_eq_nodeMatrix z x y hC, det_nodeMatrix _ hC]

/-- The pencil is invertible exactly where all the linear factors are units. -/
theorem isUnit_pencil_iff :
    IsUnit (pencil C z x y) ↔ ∀ i, IsUnit (x - y * z i) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_pencil z x y hC]
  simp only [IsUnit.prod_iff, Finset.mem_univ, forall_true_left]

/-- The frame is invertible exactly when the coordinate differs from each node by a unit. -/
theorem isUnit_frame_iff (x : Rˣ) :
    IsUnit (pencil C z 1 ((x⁻¹ : Rˣ) : R)) ↔ ∀ i, IsUnit ((x : R) - z i) := by
  rw [← isUnit_smul_iff x, Units.smul_def, smul_frame, isUnit_pencil_iff z _ _ hC]
  simp only [one_mul]

/-- On the invertible locus the inverse is obtained by inverting the node factors. -/
theorem inv_pencil (hu : ∀ i, IsUnit (x - y * z i)) :
    (pencil C z x y)⁻¹ = nodeMatrix C (fun i ↦ Ring.inverse (x - y * z i)) := by
  apply Matrix.inv_eq_right_inv
  apply (C.isUnit_iff_isUnit_det.mpr hC).mul_right_inj.mp
  rw [← Matrix.mul_assoc, mul_pencil z x y hC, Matrix.mul_assoc, mul_nodeMatrix _ hC,
    ← Matrix.mul_assoc, diagonal_mul_diagonal]
  simp [fun i ↦ Ring.mul_inverse_cancel _ (hu i)]

/-- Diagonalization of the adjugate, even over the singular fibres of the pencil. -/
theorem mul_adjugate_pencil :
    C * (pencil C z x y).adjugate =
      diagonal (fun i ↦ ∏ j ∈ Finset.univ.erase i, (x - y * z j)) * C := by
  rw [pencil_eq_nodeMatrix z x y hC, nodeMatrix_def,
    Matrix.adjugate_mul_mul_of_mul_eq_one (C.nonsing_inv_mul hC), Matrix.adjugate_diagonal,
    ← nodeMatrix_def, mul_nodeMatrix _ hC]

end QPainleve.SimplePole
