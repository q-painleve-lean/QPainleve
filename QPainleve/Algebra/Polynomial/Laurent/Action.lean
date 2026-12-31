/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import Mathlib.Algebra.Algebra.Bilinear

/-! # Polynomial evaluation at the Laurent generator -/

public section

open LaurentPolynomial TauCeti

/-- Evaluation at the Laurent generator is the polynomial inclusion. -/
@[simp] theorem Polynomial.aeval_T_one {R : Type*} [CommSemiring R] :
    aeval (T 1 : R[T;T⁻¹]) = (toLaurentAlg : Polynomial R →ₐ[R] R[T;T⁻¹]) := by
  simpa only [laurentEval_laurentEvalEquiv_symm, laurentEvalEquiv_symm_apply,
    AlgHom.id_apply, AlgHom.id_comp] using
    (laurentEval_comp_toLaurentAlg (R := R)
      (laurentEvalEquiv.symm (AlgHom.id R R[T;T⁻¹]))).symm

/-- Polynomial functional calculus in the action of the Laurent generator
is the restriction of the Laurent action along the polynomial inclusion. -/
@[simp] theorem Polynomial.aeval_lsmul_T_one {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] (p : Polynomial R) (x : M) :
    aeval (Algebra.lsmul R R M (T 1 : R[T;T⁻¹])) p x = toLaurent p • x := by
  rw [aeval_algHom_apply, aeval_T_one, toLaurentAlg_apply, Algebra.lsmul_apply]
