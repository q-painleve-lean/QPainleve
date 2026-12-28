/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Projective
public import QPainleve.Algebra.Polynomial.Basis
public import TauCeti.LinearAlgebra.TensorProduct.Basis

/-! # Restricting the polynomial Koszul differential to a submodule -/

public section

open Polynomial TensorProduct TauCeti

namespace TauCeti.Polynomial

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R[X] M]
    [IsScalarTower R R[X] M]

/-- The constant coefficient of the Koszul differential comes entirely
from multiplication by the variable on the coefficient module. -/
theorem koszulDiff_coeff_zero (z : R[X] ⊗[R] M) :
    equivFinsuppOfBasisLeft (basisMonomials R) (koszulDiff R (X : R[X]) M z) 0 =
      -(X : R[X]) • equivFinsuppOfBasisLeft (basisMonomials R) z 0 := by
  induction z with
  | tmul p m => simp [basisMonomials_repr_apply, smul_comm (X : R[X])]
  | add x y hx hy => simp [hx, hy, smul_add]

/-- In positive degrees the polynomial factor contributes the previous coefficient. -/
theorem koszulDiff_coeff_succ (z : R[X] ⊗[R] M) (n : ℕ) :
    equivFinsuppOfBasisLeft (basisMonomials R) (koszulDiff R (X : R[X]) M z) (n + 1) =
      equivFinsuppOfBasisLeft (basisMonomials R) z n -
        (X : R[X]) • equivFinsuppOfBasisLeft (basisMonomials R) z (n + 1) := by
  induction z with
  | tmul p m => simp [basisMonomials_repr_apply, smul_comm (X : R[X])]
  | add x y hx hy => simp [hx, hy, smul_add, add_sub_add_comm]

/-- If membership in `U` is reflected by multiplication by `X`, then a Koszul
relation has coefficients in `U` exactly when its input has coefficients in
the inverse image of `U` under multiplication by `X`. -/
theorem comap_koszulDiff_baseChange {U : Submodule R M}
    (hu : U.comap (Algebra.lsmul R R M (X : R[X])) ≤ U) :
    (U.baseChange R[X]).comap (koszulDiff R (X : R[X]) M) =
      (U.comap (Algebra.lsmul R R M (X : R[X]))).baseChange R[X] := by
  have hc (P : Submodule R M) (x : R[X] ⊗[R] M) :
      x ∈ P.baseChange R[X] ↔ ∀ i, equivFinsuppOfBasisLeft (basisMonomials R) x i ∈ P :=
    (basisMonomials R).mem_range_lTensor_subtype_iff P x
  ext x
  rw [Submodule.mem_comap, hc, hc]
  constructor
  · intro h n
    change (X : R[X]) • equivFinsuppOfBasisLeft (basisMonomials R) x n ∈ U
    induction n with
    | zero => simpa [koszulDiff_coeff_zero] using h 0
    | succ n ih =>
      have he := h (n + 1)
      rw [koszulDiff_coeff_succ] at he
      exact (U.sub_mem_iff_right (hu ih)).mp he
  · rintro h (_ | n)
    · rw [koszulDiff_coeff_zero, neg_smul]
      exact U.neg_mem (h 0)
    · rw [koszulDiff_coeff_succ]
      exact U.sub_mem (hu (h n)) (h (n + 1))

end TauCeti.Polynomial
