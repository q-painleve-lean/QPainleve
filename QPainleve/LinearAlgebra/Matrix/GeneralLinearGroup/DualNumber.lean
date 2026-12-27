/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DualNumber

/-!
# Changing coefficients of first-order matrices
-/

public section

namespace TauCeti

variable {K R S n : Type*} [CommSemiring K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Fintype n] [DecidableEq n]

/-- Entrywise scalar extension carries both matrix coefficients along the same map. -/
@[simp] theorem mapMatrix_dualNumberMatrix (f : R →ₐ[K] S) (P Q : Matrix n n R) :
    (dualNumberMatrix P Q).map f.dualNumberMap =
      dualNumberMatrix (P.map f) (Q.map f) := by
  ext i j <;> simp

/-- A dual-number matrix is determined by the two matrix coefficients. -/
@[simp] theorem dualNumberMatrix_eq_iff (P Q P' Q' : Matrix n n R) :
    dualNumberMatrix P Q = dualNumberMatrix P' Q' ↔ P = P' ∧ Q = Q' := by
  rw [← Matrix.dualNumberEquiv.injective.eq_iff, dualNumberEquiv_dualNumberMatrix,
    dualNumberEquiv_dualNumberMatrix]
  simp [TrivSqZeroExt.ext_iff]

end TauCeti
