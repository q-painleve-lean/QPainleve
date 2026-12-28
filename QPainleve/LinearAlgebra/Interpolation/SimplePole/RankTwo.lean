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
  rw [Matrix.adjugate_fin_two_eq_trace_smul_one_sub, pencil, one_smul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, Nat.cast_ofNat, mul_two, sub_smul, add_smul]
  abel

variable {K : Type*} [Field K] {B : Matrix (Fin 2) (Fin 2) K}
    (a : Fin 2 → K) (hB : IsUnit B.det) {t : K}
include hB

/-- In rank two the inverse gauge has the two specified linear factors in
its denominator. The two nodes need not be distinct. -/
theorem inv_pencil_one_fin_two (ht : t ≠ 0) (h : ∀ i, t ≠ a i) :
    (pencil B a 1 t⁻¹)⁻¹ = (t / ((t - a 0) * (t - a 1))) •
      (t • 1 + nodeMatrix B a - (nodeMatrix B a).trace • 1) := by
  have he : pencil B a 1 t⁻¹ = t⁻¹ • pencil B a t 1 := by
    rw [pencil, pencil, one_smul, one_smul, smul_sub, smul_smul, inv_mul_cancel₀ ht, one_smul]
  apply Matrix.inv_eq_right_inv
  rw [← adjugate_pencil_fin_two, he, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_adjugate,
    det_pencil a t 1 hB, Fin.prod_univ_two, one_mul, one_mul, smul_smul, smul_smul, mul_assoc,
    div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr (h 0)) (sub_ne_zero.mpr (h 1))),
    inv_mul_cancel₀ ht, one_smul]

end QPainleve.SimplePole
