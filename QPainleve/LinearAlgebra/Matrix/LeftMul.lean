/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Reading a multiplication matrix from relations on a basis
-/

public section

open Matrix Module

namespace Algebra

/-- A matrix represents multiplication by `x` precisely when the row of
basis elements satisfies the multiplication relations after extending coefficients. -/
theorem leftMulMatrix_eq_iff_vecMul {R S ι : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] [Fintype ι] [DecidableEq ι] (b : Basis ι R S) (x : S) (M : Matrix ι ι R) :
    leftMulMatrix b x = M ↔ ⇑b ᵥ* (algebraMap R S).mapMatrix M = x • ⇑b := by
  rw [← (Matrix.toLin b b).injective.eq_iff, toLin_leftMulMatrix, funext_iff]
  have h (f g : S →ₗ[R] S) : f = g ↔ ∀ i, f (b i) = g (b i) :=
    ⟨fun e _ ↦ by rw [e], fun e ↦ b.ext e⟩
  rw [h]
  simp only [Matrix.toLin_self, LinearMap.mulLeft_apply, Pi.smul_apply, smul_eq_mul,
    vecMul, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.smul_def]
  simp_rw [Algebra.commutes, eq_comm (a := x * _)]

end Algebra
