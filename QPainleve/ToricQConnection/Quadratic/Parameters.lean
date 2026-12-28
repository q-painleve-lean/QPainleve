/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Quadratic.Degree
public import QPainleve.Algebra.Polynomial.QuadraticThrough
public import QPainleve.Algebra.Polynomial.Roots
import TauCeti.Algebra.Polynomial.LinearFactor.Basic

/-!
# Quadratic matrices from the two endpoint spectra and four norm roots

The marked norm root is the shifted last label. No separation of the
other three roots, or of any two endpoint eigenvalues, is imposed.
-/

public noncomputable section

open Polynomial Matrix
open scoped Matrix

namespace QPainleve.ToricQConnection.Quadratic

section

variable {R : Type*} [CommRing R] (k l : R) {ι : Type*} [Fintype ι] (t : ι → R)

/-- A scaled product of linear factors with one distinguished root. -/
def markedNorm : R[X] := C k * ((X - C l) * ∏ i, (X - C (t i)))

/-- Factorized form of the norm. -/
theorem markedNorm_def : markedNorm k l t = C k * ((X - C l) * ∏ i, (X - C (t i))) := by rfl

/-- Specialization keeps the distinguished factor and maps each of the other roots. -/
@[simp] theorem map_markedNorm {S : Type*} [CommRing S] (φ : R →+* S) :
    (markedNorm k l t).map φ = markedNorm (φ k) (φ l) (φ ∘ t) := by
  simp [markedNorm_def, Polynomial.map_prod, Function.comp_def]

@[simp] theorem eval_markedNorm_mark : (markedNorm k l t).eval l = 0 := by
  simp [markedNorm_def, eval_prod]

@[simp] theorem eval_markedNorm_zero : (markedNorm k l t).eval 0 = k * (-l * ∏ i, -t i) := by
  simp [markedNorm_def, eval_prod]

/-- The degree is bounded by the number of linear factors even if the scalar vanishes. -/
theorem natDegree_markedNorm_le : (markedNorm k l t).natDegree ≤ 1 + Fintype.card ι := by
  nontriviality R
  rw [markedNorm_def, X_sub_C_mul_prod_X_sub_C_eq_prod_sum]
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_finsetProd_X_sub_C_eq_card]
  simp

/-- The coefficient at the number of roots equals the scalar. -/
@[simp] theorem coeff_markedNorm : (markedNorm k l t).coeff (1 + Fintype.card ι) = k := by
  nontriviality R
  rw [markedNorm_def, X_sub_C_mul_prod_X_sub_C_eq_prod_sum, coeff_C_mul]
  have h := (monic_prod_X_sub_C (Sum.elim (fun _ : Unit ↦ l) t) Finset.univ).coeff_natDegree
  rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_sum,
    Fintype.card_unit] at h
  rw [h, mul_one]

end

variable {R : Type*} [CommRing R] (l : R)

namespace Data

variable (t : Fin 3 → R)

variable (θ₁ θ₂ κ₁ κ₂ : R) (ξ w : Rˣ)

/-- The spectral equation from the endpoint eigenvalues, the marked norm
and one torus point. At zero the determinant constraint is required to
recover both eigenvalues. -/
def ofRoots : Data R where
  a := quadraticThrough (-(θ₁ + θ₂)) (-(κ₁ + κ₂)) ξ
    (-(w : R) - (markedNorm (κ₁ * κ₂) l t).eval (ξ : R) * (↑w⁻¹ : R))
  b := markedNorm (κ₁ * κ₂) l t
  ξ := ξ
  w := w
  mark := l
  point := by
    rw [eval_quadraticThrough, sub_mul, mul_assoc, Units.inv_mul, mul_one]
    ring
  root := eval_markedNorm_mark ..

@[simp] theorem ofRoots_a :
    (ofRoots l t θ₁ θ₂ κ₁ κ₂ ξ w).a =
      quadraticThrough (-(θ₁ + θ₂)) (-(κ₁ + κ₂)) ξ
        (-(w : R) - (markedNorm (κ₁ * κ₂) l t).eval (ξ : R) * (↑w⁻¹ : R)) := by rfl

@[simp] theorem ofRoots_b :
    (ofRoots l t θ₁ θ₂ κ₁ κ₂ ξ w).b = markedNorm (κ₁ * κ₂) l t := by rfl

@[simp] theorem ofRoots_ξ : (ofRoots l t θ₁ θ₂ κ₁ κ₂ ξ w).ξ = ξ := by rfl

@[simp] theorem ofRoots_w : (ofRoots l t θ₁ θ₂ κ₁ κ₂ ξ w).w = w := by rfl

@[simp] theorem ofRoots_mark : (ofRoots l t θ₁ θ₂ κ₁ κ₂ ξ w).mark = l := by rfl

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
  rw [charpoly_eval, ofRoots_b, eval_markedNorm_zero,
    show -l * ∏ i, -t i = l * ∏ i, t i by simp [Fin.prod_univ_succ], h, ofRoots_a,
    ← coeff_zero_eq_eval_zero,
    coeff_zero_quadraticThrough, map_neg, X_sub_C_mul_X_sub_C, neg_mul,
    sub_eq_add_neg]

/-- The leading matrix has the two prescribed right eigenvalues. -/
theorem charpoly_ofRoots_quadratic :
    ((ofRoots l t θ₁ θ₂ κ₁ κ₂ ξ w).matrix.map (fun f ↦ f.coeff 2)).charpoly =
      (X - C κ₁) * (X - C κ₂) := by
  rw [charpoly_quadratic _ (by rw [ofRoots_a]; exact natDegree_quadraticThrough_le ..)
      (by rw [ofRoots_b]; exact natDegree_markedNorm_le ..),
    ofRoots_a, ofRoots_b, show (markedNorm (κ₁ * κ₂) l t).coeff 4 = κ₁ * κ₂ from
      coeff_markedNorm _ _ t, coeff_two_quadraticThrough, map_neg,
    X_sub_C_mul_X_sub_C, neg_mul, sub_eq_add_neg]

end Data

end QPainleve.ToricQConnection.Quadratic
