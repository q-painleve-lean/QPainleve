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
characteristic two. The inverse formula uses the complement of the nodes.
-/

public noncomputable section

open Matrix
open scoped Matrix

namespace QPainleve.SimplePole

variable {R : Type*} [CommRing R] (C : Matrix (Fin 2) (Fin 2) R) (z : Fin 2 → R) (x : R)

/-- The numerator of the time gauge is linear in the spectral variable. -/
theorem adjugate_pencil_fin_two :
    (pencil C z x 1).adjugate =
      x • 1 + nodeMatrix C z - (nodeMatrix C z).trace • 1 := by
  rw [Matrix.adjugate_fin_two_eq_trace_smul_one_sub, pencil_def, one_smul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, Nat.cast_ofNat, mul_two, sub_smul, add_smul]
  abel

/-- The inverse gauge over a ring when the coordinate and both node differences are units. -/
theorem inv_pencil_one_fin_two_of_units (hC : IsUnit C.det) (t : Rˣ)
    (h : ∀ i, IsUnit ((t : R) - z i)) :
    (pencil C z 1 ((t⁻¹ : Rˣ) : R))⁻¹ =
      ((t : R) * Ring.inverse (((t : R) - z 0) * ((t : R) - z 1))) •
        ((t : R) • 1 + nodeMatrix C z - (nodeMatrix C z).trace • 1) := by
  apply Matrix.inv_eq_right_inv
  apply t.isUnit.smul_left_cancel.mp
  rw [← adjugate_pencil_fin_two, ← Matrix.smul_mul, smul_frame, Matrix.mul_smul,
    Matrix.mul_adjugate, det_pencil z _ _ hC, Fin.prod_univ_two, one_mul, one_mul,
    smul_smul, mul_assoc, Ring.inverse_mul_cancel _ ((h 0).mul (h 1)), mul_one]

variable {K : Type*} [Field K] {B : Matrix (Fin 2) (Fin 2) K}
    (a : Fin 2 → K) (hB : IsUnit B.det) {t : K}
include hB

/-- In rank two the inverse gauge has the two specified linear factors in
its denominator. The two nodes need not be distinct. -/
theorem inv_pencil_one_fin_two (ht : t ≠ 0) (h : ∀ i, t ≠ a i) :
    (pencil B a 1 t⁻¹)⁻¹ = (t / ((t - a 0) * (t - a 1))) •
      (t • 1 + nodeMatrix B a - (nodeMatrix B a).trace • 1) := by
  simpa only [Units.val_inv_eq_inv_val, Units.val_mk0, Ring.inverse_eq_inv, div_eq_mul_inv]
    using inv_pencil_one_fin_two_of_units B a hB (Units.mk0 t ht)
      (fun i ↦ isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h i)))

end QPainleve.SimplePole
