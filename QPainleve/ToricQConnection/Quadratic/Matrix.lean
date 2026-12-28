/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Quadratic.Data
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Multiplication matrix in the quadratic point basis

The two section relations determine the multiplication formulas without
division on the spectral curve. The trace and determinant identify the
spectral equation over any commutative coefficient ring.
-/

public noncomputable section

open Polynomial Matrix
open scoped Matrix

namespace QPainleve.ToricQConnection.Quadratic.Data

variable {R : Type*} [CommRing R] (P : Data R)

/-- Polynomial matrix for multiplication by the second coordinate. -/
def matrix : Matrix (Fin 2) (Fin 2) R[X] :=
  !![P.diagonalEntry, P.upper;
    (X - C P.mark) * (X - C P.ξ), C (P.w : R) - C P.correction * (X - C P.ξ)]

/-- Expand the four entries of the polynomial matrix. -/
theorem matrix_def :
    P.matrix = !![P.diagonalEntry, P.upper;
      (X - C P.mark) * (X - C P.ξ), C (P.w : R) - C P.correction * (X - C P.ξ)] := by rfl

/-- The trace is the negative of the linear coefficient of the spectral equation. -/
@[simp] theorem trace_matrix : P.matrix.trace = -P.a := by
  simp [Matrix.trace_fin_two, matrix_def, diagonalEntry_def]
  ring

/-- The determinant recovers the full norm polynomial. -/
@[simp] theorem det_matrix : P.matrix.det = P.b := by
  rw [matrix_def, Matrix.det_fin_two_of, mul_comm P.upper, mul_right_comm (X - C P.mark),
    P.mul_upper, diagonalEntry_def]
  linear_combination P.mul_quotient

variable {S : Type*} [CommRing S]

/-- At every spectral value, including at a ramification point, the
two section relations imply the two multiplication formulas. -/
theorem vecMul_matrix (φ : R[X] →+* S) (z g : S)
    (hg : φ (X - C P.ξ) * g = z + φ (C (P.w : R)) + φ P.a)
    (hz : (z - φ (C (P.w : R))) * g = -φ P.quotient) :
    ![φ (X - C P.mark), g - φ (C P.correction)] ᵥ* φ.mapMatrix P.matrix =
      z • ![φ (X - C P.mark), g - φ (C P.correction)] := by
  have hu := congrArg φ P.mul_upper
  simp only [diagonalEntry_def, map_sub, map_mul] at hu hg
  rw [matrix_def]
  ext i
  fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two, diagonalEntry_def]
  · linear_combination (φ X - φ (C P.mark)) * hg
  · linear_combination hu - φ (C P.correction) * hg - hz

end QPainleve.ToricQConnection.Quadratic.Data
