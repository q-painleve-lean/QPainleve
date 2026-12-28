/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.JimboSakai.Rotation
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo

/-!
# Recovering the two linear factors from the pole equations

At the two moving roots, the adjugate equations force the constant
remainder in left division to vanish. The quotient has the original
leading coefficient and a uniquely prescribed constant term.
-/

public section

open Matrix
open scoped Matrix

namespace QPainleve.ToricQConnection.JimboSakai

variable {R : Type*} [CommRing R] {k₁ k₂ : R}
    {E M N : Matrix (Fin 2) (Fin 2) R} {A : R → Matrix (Fin 2) (Fin 2) R}

private theorem remainder (E M N : Matrix (Fin 2) (Fin 2) R) (k₁ k₂ x : R) :
    x ^ 2 • diagonal ![k₁, k₂] + x • M + N =
      before k₁ k₂ E (M + E * diagonal ![k₁, k₂]) x +
        (N + E * (M + E * diagonal ![k₁, k₂])) := by
  rw [before_def, factor_def, sub_mul, Matrix.smul_mul, one_mul, smul_add, smul_smul,
    smul_add, mul_add E, Matrix.mul_smul, sq]
  abel

private theorem pole_remainder {L S : Matrix (Fin 2) (Fin 2) R} {x : R}
    (hdet : (x • 1 - E).det = 0)
    (hpole : Matrix.adjugate (x • 1 - E) * (before k₁ k₂ E L x + S) = 0) :
    Matrix.adjugate (x • 1 - E) * S = 0 := by
  rw [mul_add, before_def, ← Matrix.mul_assoc, adjugate_mul, hdet, zero_smul, zero_mul,
    zero_add] at hpole
  exact hpole

private theorem cancel_smul {x : R} (hx : IsLeftRegular x) (h : x • E = x • M) : E = M := by
  ext i j
  exact hx (congrArg (fun A : Matrix (Fin 2) (Fin 2) R ↦ A i j) h)

/-- Two separated moving roots and the two old pole equations suffice to
factor the entire quadratic matrix. The leading diagonal may be singular. -/
theorem eq_before_of_poles {u v : R} (huv : IsLeftRegular (u - v))
    (hA : ∀ x, A x = x ^ 2 • diagonal ![k₁, k₂] + x • M + N)
    (hu : (u • 1 - E).det = 0) (hv : (v • 1 - E).det = 0)
    (h₁ : Matrix.adjugate (u • 1 - E) * A u = 0)
    (h₂ : Matrix.adjugate (v • 1 - E) * A v = 0) :
    A = before k₁ k₂ E (M + E * diagonal ![k₁, k₂]) := by
  rw [hA, remainder E] at h₁ h₂
  have he := sub_eq_zero.mpr ((pole_remainder hu h₁).trans (pole_remainder hv h₂).symm)
  rw [← sub_mul, ← adjugateFinTwoLinearMap_apply, ← adjugateFinTwoLinearMap_apply,
    ← map_sub, sub_sub_sub_cancel_right, ← sub_smul, map_smul,
    adjugateFinTwoLinearMap_apply, adjugate_one, Matrix.smul_mul, one_mul] at he
  have hz := cancel_smul huv (he.trans (smul_zero (u - v)).symm)
  funext x
  rw [hA, remainder E, hz, add_zero]


private theorem after_sub {q : R} {L : Matrix (Fin 2) (Fin 2) R} (x : R) :
    x ^ 2 • diagonal ![k₁, k₂] + x • M + N - after q k₁ k₂ E L x =
      x • (M - (L - diagonal ![k₁, k₂] * (q • E))) + (N + L * (q • E)) := by
  rw [after_def, factor_def, mul_sub, Matrix.mul_smul, mul_one, smul_add, smul_smul,
    add_mul, Matrix.smul_mul, smul_sub, smul_sub, sq]
  abel

private theorem linear_vanish {x : R} (hx : IsLeftRegular x) (h₀ : E * N = 0)
    (h : (x • 1 - E) * (x • M + N) = 0) : x • M + N = E * M := by
  rw [sub_mul, Matrix.smul_mul, one_mul, mul_add E, h₀, add_zero, Matrix.mul_smul,
    sub_eq_zero] at h
  exact cancel_smul hx h

/-- Among quadratic equations with the same leading coefficient, the
horizontal equation forces the reversed product. The two test points and their difference
need only be regular. -/
theorem eq_after_of_horizontal {u v q : R} {L : Matrix (Fin 2) (Fin 2) R}
    (hu : IsLeftRegular u) (hv : IsLeftRegular v) (huv : IsLeftRegular (u - v))
    (hA : ∀ x, A x = x ^ 2 • diagonal ![k₁, k₂] + x • M + N)
    (h : ∀ x, (x • 1 - E) * A x = before k₁ k₂ E L x * (x • 1 - q • E)) :
    A = after q k₁ k₂ E L := by
  let U := M - (L - diagonal ![k₁, k₂] * (q • E))
  let V := N + L * (q • E)
  have he (x : R) : A x - after q k₁ k₂ E L x = x • U + V := by
    rw [hA, after_sub]
  have hz (x : R) : (x • 1 - E) * (x • U + V) = 0 := by
    rw [← he, mul_sub, h, horizontal, sub_self]
  have h₀ : E * V = 0 := by simpa using hz 0
  have h₁ := linear_vanish hu h₀ (hz u)
  have h₂ := linear_vanish hv h₀ (hz v)
  have hU := sub_eq_zero.mpr (add_right_cancel (h₁.trans h₂.symm))
  rw [← sub_smul] at hU
  have hU' := cancel_smul huv (hU.trans (smul_zero (u - v)).symm)
  rw [hU', smul_zero, zero_add, mul_zero] at h₁
  funext x
  rw [← sub_eq_zero, he, hU', h₁, smul_zero, zero_add]

end QPainleve.ToricQConnection.JimboSakai
