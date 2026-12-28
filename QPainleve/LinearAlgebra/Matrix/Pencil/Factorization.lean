/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Matrix.Pencil.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo

/-!
# Recovering the two linear factors from the pole equations

At the two moving roots, the adjugate equations force the constant
remainder in left division to vanish. The quotient has the original
leading coefficient and a uniquely prescribed constant term.
-/

public section

open scoped Matrix

namespace Matrix

variable {R : Type*} [CommRing R]
    {E K M N : Matrix (Fin 2) (Fin 2) R} {A : R → Matrix (Fin 2) (Fin 2) R}

/-- Two separated moving roots and the two old pole equations suffice to
factor the entire quadratic matrix. The leading matrix may be singular. -/
theorem eq_before_of_poles {u v : R} (huv : IsLeftRegular (u - v))
    (hA : ∀ x, A x = x ^ 2 • K + x • M + N)
    (hu : (u • 1 - E).det = 0) (hv : (v • 1 - E).det = 0)
    (h₁ : Matrix.adjugate (u • 1 - E) * A u = 0)
    (h₂ : Matrix.adjugate (v • 1 - E) * A v = 0) :
    A = fun x ↦ (x • 1 - E) * (x • K + (M + E * K)) := by
  rw [hA, quadratic_eq_mul_add_remainder E] at h₁ h₂
  have he := sub_eq_zero.mpr ((adjugate_mul_remainder_eq_zero hu h₁).trans
    (adjugate_mul_remainder_eq_zero hv h₂).symm)
  rw [← sub_mul, ← adjugateFinTwoLinearMap_apply, ← adjugateFinTwoLinearMap_apply,
    ← map_sub, sub_sub_sub_cancel_right, ← sub_smul, map_smul,
    adjugateFinTwoLinearMap_apply, adjugate_one, Matrix.smul_mul, one_mul] at he
  have hz := huv.matrix (he.trans (smul_zero (u - v)).symm)
  funext x
  rw [hA, quadratic_eq_mul_add_remainder E, hz, add_zero]


/-- Among quadratic equations with the same leading coefficient, the
horizontal equation forces the reversed product. The two test points and their difference
need only be regular. -/
theorem eq_after_of_horizontal {u v q : R} {L : Matrix (Fin 2) (Fin 2) R}
    (hu : IsLeftRegular u) (hv : IsLeftRegular v) (huv : IsLeftRegular (u - v))
    (hA : ∀ x, A x = x ^ 2 • K + x • M + N)
    (h : ∀ x, (x • 1 - E) * A x = (x • 1 - E) * (x • K + L) * (x • 1 - q • E)) :
    A = fun x ↦ (x • K + L) * (x • 1 - q • E) := by
  let U := M - (L - K * (q • E))
  let V := N + L * (q • E)
  have he (x : R) : A x - (x • K + L) * (x • 1 - q • E) = x • U + V := by
    rw [hA, quadratic_sub_mul_linear]
  have hz (x : R) : (x • 1 - E) * (x • U + V) = 0 := by
    rw [← he, mul_sub, h, Matrix.mul_assoc, sub_self]
  have h₀ : E * V = 0 := by simpa using hz 0
  have h₁ := linear_vanish hu h₀ (hz u)
  have h₂ := linear_vanish hv h₀ (hz v)
  have hU := sub_eq_zero.mpr (add_right_cancel (h₁.trans h₂.symm))
  rw [← sub_smul] at hU
  have hU' := huv.matrix (hU.trans (smul_zero (u - v)).symm)
  rw [hU', smul_zero, zero_add, mul_zero] at h₁
  funext x
  rw [← sub_eq_zero, he, hU', h₁, smul_zero, zero_add]

end Matrix
