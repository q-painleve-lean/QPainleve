/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Interpolation.SimplePole.Pencil
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo

/-!
# The two-by-two inverse interpolation matrix

The numerator identity works over arbitrary rings, including in
characteristic two. The inverse formula uses the ring inverse of the determinant.
-/

public noncomputable section

open Matrix
open scoped Matrix

namespace QPainleve.SimplePole

variable {R : Type*} [CommRing R] (C : Matrix (Fin 2) (Fin 2) R) (z : Fin 2 → R)

/-- The adjugate of the homogeneous pencil is linear in its coordinates. -/
theorem adjugate_pencil_fin_two (x y : R) :
    (pencil C z x y).adjugate =
      x • 1 + y • nodeMatrix C z - (y * (nodeMatrix C z).trace) • 1 := by
  rw [Matrix.adjugate_fin_two_eq_trace_smul_one_sub, pencil_def,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul, Nat.cast_ofNat, mul_two, sub_smul, add_smul]
  abel

/-- The inverse homogeneous pencil in rank two, including its value at singular matrices. -/
theorem inv_pencil_fin_two (hC : IsUnit C.det) (x y : R) :
    (pencil C z x y)⁻¹ = Ring.inverse ((x - y * z 0) * (x - y * z 1)) •
      (x • 1 + y • nodeMatrix C z - (y * (nodeMatrix C z).trace) • 1) := by
  rw [Matrix.inv_def, det_pencil z _ _ hC, Fin.prod_univ_two, adjugate_pencil_fin_two]

/-- At a unit coordinate the time gauge has the two node differences as its factors. -/
theorem inv_pencil_one_fin_two_of_units (hC : IsUnit C.det) (t : Rˣ) :
    (pencil C z 1 ((t⁻¹ : Rˣ) : R))⁻¹ =
      ((t : R) * Ring.inverse (((t : R) - z 0) * ((t : R) - z 1))) •
        ((t : R) • 1 + nodeMatrix C z - (nodeMatrix C z).trace • 1) := by
  have ht : ((t : R) • (1 : Matrix (Fin 2) (Fin 2) R))⁻¹ = ((t⁻¹ : Rˣ) : R) • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, one_mul]
  have hi := inv_pencil_fin_two C z hC (t : R) 1
  rw [← smul_frame, ← Matrix.one_mul (pencil C z 1 _), ← Matrix.smul_mul, Matrix.mul_inv_rev,
    ht, Matrix.mul_smul, Matrix.mul_one] at hi
  simp only [one_smul, one_mul] at hi
  rw [mul_smul, ← hi, smul_smul, Units.mul_inv, one_smul]

variable {K : Type*} [Field K] {B : Matrix (Fin 2) (Fin 2) K}
    (a : Fin 2 → K) (hB : IsUnit B.det) {t : K}
include hB

/-- In rank two the time gauge has the two specified linear factors in
its denominator. The two nodes need not be distinct. -/
theorem inv_pencil_one_fin_two (ht : t ≠ 0) :
    (Matrix.rightFactorGauge t (nodeMatrix B a))⁻¹ = (t / ((t - a 0) * (t - a 1))) •
      (t • 1 + nodeMatrix B a - (nodeMatrix B a).trace • 1) := by
  simpa only [Units.val_inv_eq_inv_val, Units.val_mk0, Ring.inverse_eq_inv,
    div_eq_mul_inv, pencil_eq_rightFactorGauge]
    using inv_pencil_one_fin_two_of_units B a hB (Units.mk0 t ht)

end QPainleve.SimplePole
