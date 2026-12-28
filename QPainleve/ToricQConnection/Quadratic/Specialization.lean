/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Quadratic.Gauge
public import QPainleve.ToricQConnection.Quadratic.Parameters

/-!
# Specialization of the quadratic construction

The monic quotients and the correction term commute with arbitrary
coefficient homomorphisms, including specializations in which the marked
root and the first coordinate of the point become equal.
-/

public noncomputable section

open Polynomial Matrix
open scoped Matrix

namespace QPainleve.ToricQConnection.Quadratic.Data

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (P : Data R) (φ : R →+* S)

/-- Change the coefficient ring of the spectral equation and both points. -/
def map : Data S where
  a := P.a.map φ
  b := P.b.map φ
  ξ := φ P.ξ
  w := Units.map φ P.w
  mark := φ P.mark
  point := by simpa using congrArg φ P.point
  root := by simp [P.root]

@[simp] theorem map_a : (P.map φ).a = P.a.map φ := by rfl
@[simp] theorem map_b : (P.map φ).b = P.b.map φ := by rfl
@[simp] theorem map_ξ : (P.map φ).ξ = φ P.ξ := by rfl
@[simp] theorem map_w : (P.map φ).w = Units.map φ P.w := by rfl
@[simp] theorem map_mark : (P.map φ).mark = φ P.mark := by rfl

@[simp] theorem map_id : P.map (RingHom.id R) = P := by
  cases P
  simp [map]

/-- Successive specializations compose. -/
theorem map_map (ψ : S →+* T) : (P.map φ).map ψ = P.map (ψ.comp φ) := by
  simp [map, Polynomial.map_map, Units.ext_iff]

/-- Specializing a spectral equation built from roots specializes each parameter. -/
@[simp] theorem map_ofRoots (l : R) (t : Fin 3 → R) (θ₁ θ₂ κ₁ κ₂ : R) (ξ w : Rˣ) :
    (ofRoots l t θ₁ θ₂ κ₁ κ₂ ξ w).map φ =
      ofRoots (φ l) (φ ∘ t) (φ θ₁) (φ θ₂) (φ κ₁) (φ κ₂) (Units.map φ ξ) (Units.map φ w) := by
  have hb : (quartic (κ₁ * κ₂) l t).map φ = quartic (φ κ₁ * φ κ₂) (φ l) (φ ∘ t) := by
    simp [quartic_def, Polynomial.map_prod, Function.comp_def]
  apply Data.ext
  · rw [map_a, ofRoots_a, ofRoots_a, quadraticThrough_def, quadraticThrough_def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    simp only [map_sub, map_mul, map_neg, map_add, map_pow, ← eval_map_apply, hb]
    rfl
  · rw [map_b, ofRoots_b, ofRoots_b, hb]
  all_goals simp

/-- Monic division at the spectral point commutes with specialization. -/
@[simp] theorem map_quotient : P.quotient.map φ = (P.map φ).quotient := by
  rw [quotient_def, quotient_def, map_divByMonic φ (monic_X_sub_C _)]
  simp

/-- The correction can be specialized on the collision locus. -/
@[simp] theorem map_correction : φ P.correction = (P.map φ).correction := by
  rw [correction_def, correction_def, map_mark, ← map_quotient, eval_map_apply,
    map_mul, map_w, ← map_inv]
  rfl

@[simp] theorem map_diagonalEntry : P.diagonalEntry.map φ = (P.map φ).diagonalEntry := by
  simp [-map_correction, diagonalEntry_def, P.map_correction φ]

@[simp] theorem map_upper : P.upper.map φ = (P.map φ).upper := by
  rw [upper_def, upper_def, map_divByMonic φ (monic_X_sub_C _)]
  simp [-map_correction, P.map_correction φ]

/-- The multiplication matrix specializes entrywise. -/
@[simp] theorem map_matrix :
    P.matrix.map (Polynomial.map φ) = (P.map φ).matrix := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [-map_correction, matrix_def, P.map_correction φ]

/-- Change of the marked factor commutes with specialization. -/
@[simp] theorem map_modified (t : R[X]) :
    (P.modified t).map (Polynomial.map φ) = (P.map φ).modified (t.map φ) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [-map_correction, modified_def, P.map_correction φ,
      map_divByMonic φ (monic_X_sub_C P.mark)]

end QPainleve.ToricQConnection.Quadratic.Data
