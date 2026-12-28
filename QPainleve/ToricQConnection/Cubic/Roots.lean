/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cubic.Point
public import QPainleve.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Nine labelled roots of the cubic norm

Multiplicities are retained. The value of the derivative detects separation
from the other labels independently of the interpolation problem. Shifting
the ninth label by the period enforces the constant coefficient condition.
-/

public noncomputable section

open Polynomial Lagrange

namespace QPainleve.ToricQConnection.Cubic

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- Existence and uniqueness for the factorized norm are equivalent to
the product condition. This allows colliding boundary labels. -/
theorem existsUnique_ofRoots_iff (k : Rˣ) (p : ι → R) (x y : Rˣ) (hp : Fintype.card ι = 9) :
    (∃! P : Equation R, P.norm k = scaledNodal ((k : R) ^ 3) p ∧ P.value x (ordinate k x y) = 0) ↔
      (k : R) ^ 3 * (∏ i, -p i) = 1 := by
  rw [Equation.existsUnique_through_iff]
  have hd := degree_scaledNodal_lt ((k : R) ^ 3) p
  have hc := coeff_card_scaledNodal ((k : R) ^ 3) p
  rw [hp] at hd hc
  exact and_iff_right hd |>.trans ((and_iff_left hc).trans (by rw [coeff_zero_scaledNodal]))

/-- The constant coefficient with the period shift included. -/
theorem coeff_zero_shifted (k : R) (r : Fin 8 → R) (l q : R) :
    (scaledNodal (k ^ 3) (Fin.snoc r (q * l))).coeff 0 =
      -(q * k ^ 3 * ((∏ i, r i) * l)) := by
  rw [coeff_zero_scaledNodal, Finset.prod_neg, Fin.prod_univ_castSucc, Fin.snoc_last]
  simp
  ring

/-- Omitting the shift changes the required constant term to `1/q`. -/
theorem coeff_zero_unshifted (k : R) (r : Fin 8 → R) (l : R) (q : Rˣ)
    (h : (q : R) * k ^ 3 * ((∏ i, r i) * l) = -1) :
    (scaledNodal (k ^ 3) (Fin.snoc r l)).coeff 0 = (↑q⁻¹ : R) := by
  apply q.isUnit.isRegular.left
  dsimp only
  have he := coeff_zero_shifted k r l 1
  rw [one_mul, one_mul] at he
  rw [Units.mul_inv, he, mul_neg, ← mul_assoc, h, neg_neg]

/-- With the shift the period identity gives the unique cubic through
any prescribed torus point. -/
theorem existsUnique_shifted (k : Rˣ) (r : Fin 8 → R) (l q : R) (x y : Rˣ)
    (h : q * (k : R) ^ 3 * ((∏ i, r i) * l) = -1) :
    ∃! P : Equation R, P.norm k = scaledNodal ((k : R) ^ 3) (Fin.snoc r (q * l)) ∧
      P.value x (ordinate k x y) = 0 := by
  rw [existsUnique_ofRoots_iff _ _ _ _ (by simp), ← coeff_zero_scaledNodal,
    coeff_zero_shifted, h, neg_neg]

end QPainleve.ToricQConnection.Cubic
