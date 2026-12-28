/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Quadratic.Degree
public import QPainleve.Algebra.Polynomial.QuadraticThrough
import TauCeti.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic matrices from the two endpoint spectra and four norm roots

The marked norm root is the shifted last label. No separation of the
other three roots, or of any two endpoint eigenvalues, is imposed.
-/

public noncomputable section

open Polynomial Matrix
open scoped Matrix

namespace QPainleve.ToricQConnection.Quadratic

variable {R : Type*} [CommRing R] (k l : R) (t : Fin 3 → R)

/-- The scaled quartic with one distinguished and three other roots. -/
def quartic : R[X] := C k * ((X - C l) * ∏ i, (X - C (t i)))

/-- Factorized form of the norm. -/
theorem quartic_def : quartic k l t = C k * ((X - C l) * ∏ i, (X - C (t i))) := by rfl

@[simp] theorem eval_quartic_mark : (quartic k l t).eval l = 0 := by
  simp [quartic_def]

@[simp] theorem eval_quartic_zero : (quartic k l t).eval 0 = k * (l * ∏ i, t i) := by
  simp [quartic_def, Fin.prod_univ_succ]

/-- The expected quartic bound holds even if the scalar vanishes. -/
theorem natDegree_quartic_le : (quartic k l t).natDegree ≤ 4 := by
  nontriviality R
  rw [quartic_def]
  apply (natDegree_C_mul_le _ _).trans
  exact natDegree_mul_le.trans (Nat.add_le_add (by simp : (X - C l).natDegree ≤ 1)
    ((natDegree_prod_le _ _).trans (by simp : _ ≤ 3)))

@[simp] theorem coeff_four_quartic : (quartic k l t).coeff 4 = k := by
  nontriviality R
  rw [quartic_def, coeff_C_mul]
  have h : (X - C l).natDegree ≤ 1 := by simp
  have ht : (∏ i, (X - C (t i))).natDegree ≤ 3 :=
    (natDegree_prod_le _ _).trans (by simp)
  rw [show 4 = 1 + 3 from rfl, coeff_mul_add_eq_of_natDegree_le h ht]
  have he := coeff_prod_sum_eq_of_natDegree_le Finset.univ
    (fun i ↦ X - C (t i)) (fun _ ↦ 1) (by simp)
  simpa using congrArg (k * ·) he

namespace Data

variable (θ₁ θ₂ κ₁ κ₂ : R) (ξ w : Rˣ)

/-- The spectral equation from the endpoint eigenvalues, the marked norm
and one torus point. At zero the determinant constraint is required to
recover both eigenvalues. -/
def ofRoots : Data R where
  a := quadraticThrough (-(θ₁ + θ₂)) (-(κ₁ + κ₂)) ξ
    (-(w : R) - (quartic (κ₁ * κ₂) l t).eval (ξ : R) * (↑w⁻¹ : R))
  b := quartic (κ₁ * κ₂) l t
  ξ := ξ
  w := w
  mark := l
  point := by
    rw [eval_quadraticThrough, sub_mul, mul_assoc, Units.inv_mul, mul_one]
    ring
  root := eval_quartic_mark ..

@[simp] theorem ofRoots_a :
    (ofRoots l t θ₁ θ₂ κ₁ κ₂ ξ w).a =
      quadraticThrough (-(θ₁ + θ₂)) (-(κ₁ + κ₂)) ξ
        (-(w : R) - (quartic (κ₁ * κ₂) l t).eval (ξ : R) * (↑w⁻¹ : R)) := by rfl

@[simp] theorem ofRoots_b :
    (ofRoots l t θ₁ θ₂ κ₁ κ₂ ξ w).b = quartic (κ₁ * κ₂) l t := by rfl

@[simp] theorem ofRoots_ξ : (ofRoots l t θ₁ θ₂ κ₁ κ₂ ξ w).ξ = ξ := by rfl

@[simp] theorem ofRoots_w : (ofRoots l t θ₁ θ₂ κ₁ κ₂ ξ w).w = w := by rfl

@[simp] theorem ofRoots_mark : (ofRoots l t θ₁ θ₂ κ₁ κ₂ ξ w).mark = l := by rfl

/-- The point condition gives the value prescribed for the remaining interpolation. -/
theorem eval_a_at_point (P : Data R) :
    P.a.eval P.ξ = -(P.w : R) - P.b.eval P.ξ * (↑P.w⁻¹ : R) := by
  apply P.w.isUnit.mul_left_inj.mp
  rw [sub_mul, mul_assoc, Units.inv_mul, mul_one]
  linear_combination P.point

/-- Two boundary coefficients and the point determine the linear coefficient
of the spectral equation uniquely. -/
theorem a_eq_quadraticThrough (P : Data R) (hξ : IsUnit P.ξ) (ha : P.a.natDegree ≤ 2) :
    P.a = quadraticThrough (P.a.coeff 0) (P.a.coeff 2) hξ.unit
      (-(P.w : R) - P.b.eval P.ξ * (↑P.w⁻¹ : R)) :=
  (eq_quadraticThrough_iff ..).mpr ⟨ha, rfl, rfl, P.eval_a_at_point⟩

/-- The constant matrix has the two left eigenvalues when the norm is balanced. -/
theorem charpoly_ofRoots_zero (h : κ₁ * κ₂ * (l * ∏ i, t i) = θ₁ * θ₂) :
    ((ofRoots l t θ₁ θ₂ κ₁ κ₂ ξ w).matrix.map (eval 0)).charpoly =
      (X - C θ₁) * (X - C θ₂) := by
  rw [charpoly_eval, ofRoots_b, eval_quartic_zero, h, ofRoots_a, ← coeff_zero_eq_eval_zero,
    coeff_zero_quadraticThrough, map_neg, map_add, map_mul]
  ring

/-- The leading matrix has the two prescribed right eigenvalues. -/
theorem charpoly_ofRoots_quadratic :
    ((ofRoots l t θ₁ θ₂ κ₁ κ₂ ξ w).matrix.map (fun f ↦ f.coeff 2)).charpoly =
      (X - C κ₁) * (X - C κ₂) := by
  rw [charpoly_quadratic _ (by rw [ofRoots_a]; exact natDegree_quadraticThrough_le ..)
      (by rw [ofRoots_b]; exact natDegree_quartic_le ..),
    ofRoots_a, ofRoots_b, coeff_four_quartic, coeff_two_quadraticThrough, map_neg,
    map_add, map_mul]
  ring

end Data

end QPainleve.ToricQConnection.Quadratic
