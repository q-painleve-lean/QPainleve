/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cubic.Point
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Nine labelled roots of the cubic norm

Multiplicities are retained. The value of the derivative detects separation
from the other labels independently of the interpolation problem. Shifting
the ninth label by the period enforces the constant coefficient condition.
-/

public noncomputable section

open Polynomial

namespace QPainleve.ToricQConnection.Cubic

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

section Roots

variable (a : R) (p : ι → R)

/-- The nodal polynomial with prescribed scale and labels, allowing repetitions. -/
def normFromRoots : R[X] := C a * Lagrange.nodal Finset.univ p

theorem normFromRoots_def : normFromRoots a p = C a * ∏ i, (X - C (p i)) := by
  rw [normFromRoots, Lagrange.nodal_eq]

theorem degree_normFromRoots_lt :
    (normFromRoots a p).degree < ↑(Fintype.card ι + 1) := by
  rcases subsingleton_or_nontrivial R with h | h
  · rw [Subsingleton.elim (normFromRoots a p) 0, degree_zero]
    exact WithBot.bot_lt_coe _
  rw [normFromRoots]
  apply degree_le_natDegree.trans_lt
  exact_mod_cast (natDegree_C_mul_le _ _).trans_lt
    (by simp [Lagrange.natDegree_nodal] : _ < Fintype.card ι + 1)

@[simp] theorem coeff_card_normFromRoots :
    (normFromRoots a p).coeff (Fintype.card ι) = a := by
  nontriviality R
  have h := (Lagrange.nodal_monic (s := Finset.univ) (v := p)).coeff_natDegree
  rw [normFromRoots, coeff_C_mul]
  rw [Lagrange.natDegree_nodal, Finset.card_univ] at h
  rw [h, mul_one]

/-- In the convention `eᵢ = -pᵢ`, this is the scale times the product of the eᵢ. -/
theorem coeff_zero_normFromRoots :
    (normFromRoots a p).coeff 0 = a * ∏ i, -p i := by
  simp [coeff_zero_eq_eval_zero, normFromRoots, Lagrange.eval_nodal]

@[simp] theorem eval_normFromRoots (i : ι) : (normFromRoots a p).eval (p i) = 0 := by
  rw [normFromRoots, eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_univ i), mul_zero]

variable [DecidableEq ι] in
/-- At each label the derivative records all differences from that label. -/
theorem eval_derivative_normFromRoots (i : ι) :
    (normFromRoots a p).derivative.eval (p i) =
      a * ∏ j ∈ Finset.univ.erase i, (p i - p j) := by
  rw [normFromRoots, derivative_C_mul, eval_mul, eval_C,
    Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i), Lagrange.eval_nodal]

/-- A labelled zero is simple in every residue field exactly when its
scale and all differences from the other labels are units. -/
theorem isUnit_eval_derivative_iff (i : ι) :
    IsUnit ((normFromRoots a p).derivative.eval (p i)) ↔
      IsUnit a ∧ ∀ j, j ≠ i → IsUnit (p i - p j) := by
  classical
  simp [eval_derivative_normFromRoots, IsUnit.mul_iff, IsUnit.prod_iff]

end Roots

/-- Existence and uniqueness for the factorized norm are equivalent to
the product condition. This allows colliding boundary labels. -/
theorem existsUnique_ofRoots_iff (k : Rˣ) (p : ι → R) (x y : Rˣ) (hp : Fintype.card ι = 9) :
    (∃! P : Equation R, P.norm k = normFromRoots ((k : R) ^ 3) p ∧ P.value x (ordinate k x y) = 0) ↔
      (k : R) ^ 3 * (∏ i, -p i) = 1 := by
  rw [Equation.existsUnique_through_iff]
  have hd := degree_normFromRoots_lt ((k : R) ^ 3) p
  have hc := coeff_card_normFromRoots ((k : R) ^ 3) p
  rw [hp] at hd hc
  exact and_iff_right hd |>.trans ((and_iff_left hc).trans (by rw [coeff_zero_normFromRoots]))

/-- The constant coefficient with the period shift included. -/
theorem coeff_zero_shifted (k : R) (r : Fin 8 → R) (l q : R) :
    (normFromRoots (k ^ 3) (Fin.snoc r (q * l))).coeff 0 =
      -(q * k ^ 3 * ((∏ i, r i) * l)) := by
  rw [coeff_zero_normFromRoots, Finset.prod_neg, Fin.prod_univ_castSucc, Fin.snoc_last]
  simp
  ring

/-- Omitting the shift changes the required constant term to `1/q`. -/
theorem coeff_zero_unshifted (k : R) (r : Fin 8 → R) (l : R) (q : Rˣ)
    (h : (q : R) * k ^ 3 * ((∏ i, r i) * l) = -1) :
    (normFromRoots (k ^ 3) (Fin.snoc r l)).coeff 0 = (↑q⁻¹ : R) := by
  apply q.isUnit.isRegular.left
  dsimp only
  have he := coeff_zero_shifted k r l 1
  rw [one_mul, one_mul] at he
  rw [Units.mul_inv, he, mul_neg, ← mul_assoc, h, neg_neg]

/-- With the shift the period identity gives the unique cubic through
any prescribed torus point. -/
theorem existsUnique_shifted (k : Rˣ) (r : Fin 8 → R) (l q : R) (x y : Rˣ)
    (h : q * (k : R) ^ 3 * ((∏ i, r i) * l) = -1) :
    ∃! P : Equation R, P.norm k = normFromRoots ((k : R) ^ 3) (Fin.snoc r (q * l)) ∧
      P.value x (ordinate k x y) = 0 := by
  rw [existsUnique_ofRoots_iff _ _ _ _ (by simp), ← coeff_zero_normFromRoots,
    coeff_zero_shifted, h, neg_neg]

end QPainleve.ToricQConnection.Cubic
