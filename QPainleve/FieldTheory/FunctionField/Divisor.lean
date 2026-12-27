/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-! # Degree bounds and changes of frame over function fields -/

public section

open Finset Module TauCeti.AlgebraicGeometry

namespace TauCeti.Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A partial sum weighted by the residue degrees is bounded by the degree
if all omitted coefficients are nonnegative. -/
theorem sum_coeff_mul_degree_le_degree (D : Divisor K F) (s : Finset (Place K F))
    (hout : ∀ P ∉ s, 0 ≤ D.coeff P) :
    ∑ P ∈ s, D.coeff P * (P.degree : ℤ) ≤ Divisor.degree D := by
  classical
  calc
    _ ≤ ∑ P ∈ s ∪ D.support, D P * (P.degree : ℤ) :=
      sum_le_sum_of_subset_of_nonneg subset_union_left fun P _ hP ↦
        mul_nonneg (hout P hP) (Int.natCast_nonneg _)
    _ = Divisor.degree D := by
      rw [Divisor.degree_apply]
      exact (Finsupp.sum_of_support_subset D subset_union_right
        (fun P n ↦ n * (P.degree : ℤ)) (fun _ _ ↦ zero_mul _)).symm

/-- At places of degree one the sum of coefficients is bounded by the degree
when every coefficient outside the chosen set is nonnegative. Poles inside
the set are allowed, and the remaining places may have any residue degree. -/
theorem sum_coeff_le_degree (D : Divisor K F) (s : Finset (Place K F))
    (h : ∀ P ∈ s, P.degree = 1) (hout : ∀ P ∉ s, 0 ≤ D.coeff P) :
    ∑ P ∈ s, D.coeff P ≤ Divisor.degree D := by
  refine le_trans (le_of_eq ?_) (sum_coeff_mul_degree_le_degree D s hout)
  exact sum_congr rfl fun P hP ↦ by rw [h P hP, Nat.cast_one, mul_one]

section Frames

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F V]
  (hF : IsFunctionField K F) (e : Place K F → Basis ι F V) (b c : Basis ι F V)
  {D E : Divisor K F}

/-- Changing the rational basis adds the principal divisor of its transition determinant
to the divisor measured in the given local bases. -/
theorem ord_det_eq_coeff_add_principal
    (hD : ∀ P, D.coeff P = P.ord ((e P).det b)) (P : Place K F) :
    P.ord ((e P).det c) =
      (D + principal hF (Units.mk0 _ (b.isUnit_det c).ne_zero)).coeff P := by
  rw [WeilDivisor.coeff_add, hD, coeff_principal, Units.val_mk0,
    ← P.ord_mul ((e P).isUnit_det b).ne_zero (b.isUnit_det c).ne_zero, Basis.det_mul_det]

include hF in
/-- The degree of the determinant divisor of a family of local bases
is independent of the rational basis used to compute it. -/
theorem degree_eq_of_coeff_eq_ord_det
    (hD : ∀ P, D.coeff P = P.ord ((e P).det b))
    (hE : ∀ P, E.coeff P = P.ord ((e P).det c)) :
    Divisor.degree E = Divisor.degree D := by
  have he : E = D + principal hF (Units.mk0 _ (b.isUnit_det c).ne_zero) :=
    WeilDivisor.ext fun P ↦ (hE P).trans (ord_det_eq_coeff_add_principal hF e b c hD P)
  rw [he, map_add, degree_principal, add_zero]

end Frames

end TauCeti.Divisor
