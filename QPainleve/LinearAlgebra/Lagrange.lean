/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Lagrange

/-! # Scaled nodal polynomials with labelled roots -/

public noncomputable section

open Polynomial

namespace Lagrange

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

variable (a : R) (p : ι → R)

/-- The nodal polynomial with prescribed scale and labels, allowing repetitions. -/
def scaledNodal : R[X] := C a * Lagrange.nodal Finset.univ p

theorem scaledNodal_def : scaledNodal a p = C a * ∏ i, (X - C (p i)) := by
  rw [scaledNodal, Lagrange.nodal_eq]

theorem degree_scaledNodal_lt :
    (scaledNodal a p).degree < ↑(Fintype.card ι + 1) := by
  rcases subsingleton_or_nontrivial R with h | h
  · rw [Subsingleton.elim (scaledNodal a p) 0, degree_zero]
    exact WithBot.bot_lt_coe _
  rw [scaledNodal]
  apply degree_le_natDegree.trans_lt
  exact_mod_cast (natDegree_C_mul_le _ _).trans_lt
    (by simp [Lagrange.natDegree_nodal] : _ < Fintype.card ι + 1)

@[simp] theorem coeff_card_scaledNodal :
    (scaledNodal a p).coeff (Fintype.card ι) = a := by
  nontriviality R
  have h := (Lagrange.nodal_monic (s := Finset.univ) (v := p)).coeff_natDegree
  rw [scaledNodal, coeff_C_mul]
  rw [Lagrange.natDegree_nodal, Finset.card_univ] at h
  rw [h, mul_one]

/-- In the convention `eᵢ = -pᵢ`, this is the scale times the product of the eᵢ. -/
theorem coeff_zero_scaledNodal :
    (scaledNodal a p).coeff 0 = a * ∏ i, -p i := by
  simp [coeff_zero_eq_eval_zero, scaledNodal, Lagrange.eval_nodal]

@[simp] theorem eval_scaledNodal (i : ι) : (scaledNodal a p).eval (p i) = 0 := by
  rw [scaledNodal, eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_univ i), mul_zero]

variable [DecidableEq ι] in
/-- At each label the derivative records all differences from that label. -/
theorem eval_derivative_scaledNodal (i : ι) :
    (scaledNodal a p).derivative.eval (p i) =
      a * ∏ j ∈ Finset.univ.erase i, (p i - p j) := by
  rw [scaledNodal, derivative_C_mul, eval_mul, eval_C,
    Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i), Lagrange.eval_nodal]

/-- A labelled zero is simple in every residue field exactly when its
scale and all differences from the other labels are units. -/
theorem isUnit_eval_derivative_scaledNodal_iff (i : ι) :
    IsUnit ((scaledNodal a p).derivative.eval (p i)) ↔
      IsUnit a ∧ ∀ j, j ≠ i → IsUnit (p i - p j) := by
  classical
  simp [eval_derivative_scaledNodal, IsUnit.mul_iff, IsUnit.prod_iff]

variable {S : Type*} [CommRing S]

@[simp] theorem map_scaledNodal (f : R →+* S) :
    (scaledNodal a p).map f = scaledNodal (f a) (f ∘ p) := by
  simp [scaledNodal_def, ← Lagrange.nodal_eq, Function.comp_def]

end Lagrange
