/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Quadratic.Gauge
public import QPainleve.LinearAlgebra.Matrix.RowImage
public import QPainleve.RingTheory.Ideal.Section
public import Mathlib.Algebra.Polynomial.AlgebraMap
import TauCeti.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-!
# Recovering the marked spectral point on the torus

Drop the first row of the modified presentation `I - y A`. The two entries
of the remaining row generate the point ideal. This calculation is
independent of the replacement polynomial in the first row.
-/

public noncomputable section

open Polynomial Matrix
open scoped Matrix

universe u

namespace QPainleve.ToricQConnection.Quadratic.Data

variable {R : Type*} {S : Type u} [CommRing R] [CommRing S] (P : Data R) (t : R[X])

/-- The ideal presented by the last row, over any test ring with invertible `y`. -/
theorem range_last_row (φ : R[X] →+* S) (y : Sˣ) :
    LinearMap.range (LinearMap.proj 1 ∘ₗ
      (1 - (y : S) • φ.mapMatrix (P.modified t)).mulVecLin) =
        Ideal.span {φ X - φ (C P.ξ), 1 - (y : S) * φ (C (P.w : R))} := by
  rw [Matrix.range_proj_mulVecLin, Fin.range_fin_two]
  have he : 1 - (y : S) * (φ (C (P.w : R)) - φ (C P.correction) * (φ X - φ (C P.ξ))) =
      1 - (y : S) * φ (C (P.w : R)) +
        ((y : S) * φ (C P.correction)) * (φ X - φ (C P.ξ)) := by ring
  simp only [modified_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sub, map_mul, he,
    one_ne_zero, ↓reduceIte, zero_sub, ← neg_mul]
  rw [Ideal.span_insert, Ideal.span_singleton_mul_left_unit y.isUnit.neg,
    ← Ideal.span_insert, Ideal.span_pair_add_mul_left]

variable [Algebra R S]

/-- When the two coordinates determine algebra maps the image is the kernel of evaluation
at `(ξ, 1/w)`. The assertion also works on a closed subscheme containing the point. -/
theorem range_last_row_eq_ker (x : S) (y : Sˣ)
    (hs : ∀ {T : Type u} [CommRing T] [Algebra R T] (f g : S →ₐ[R] T),
      (∀ a ∈ ({x, (y : S)} : Set S), f a = g a) → f = g)
    (p : S →ₐ[R] R) (hx : p x = P.ξ) (hy : p y = (↑P.w⁻¹ : R)) :
    LinearMap.range (LinearMap.proj 1 ∘ₗ
      (1 - (y : S) • ((aeval (R := R) (x : S)) : R[X] →+* S).mapMatrix (P.modified t)).mulVecLin) =
        RingHom.ker (p : S →+* R) := by
  rw [range_last_row, p.ker_eq_span_of_ext hs, Set.image_pair]
  simp only [AlgHom.coe_toRingHom, aeval_X, aeval_C, hx, hy]
  have he : 1 - (y : S) * algebraMap R S (P.w : R) =
      -(algebraMap R S (P.w : R)) * ((y : S) - algebraMap R S (↑P.w⁻¹ : R)) := by
    rw [neg_mul, mul_sub, ← map_mul, Units.mul_inv, map_one, neg_sub, mul_comm]
  rw [he, Ideal.span_insert, Ideal.span_singleton_mul_left_unit (P.w.isUnit.map _).neg,
    ← Ideal.span_insert]

end QPainleve.ToricQConnection.Quadratic.Data
