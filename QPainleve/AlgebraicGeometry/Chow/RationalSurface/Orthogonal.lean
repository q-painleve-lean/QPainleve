/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic

import TauCeti.LinearAlgebra.QuadraticForm.LightCone

/-!
# Negative definiteness of the orthogonal to a positive class

On a rational surface the real Hodge index theorem descends to the integral
Picard lattice, since extension of scalars on a free lattice is injective.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry.Chow

universe u

variable (K : Type u) [Field K] [IsAlgClosed K]
  (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of K))]
  [X.IsProjectiveOver K] [SmoothOfRelativeDimension 2 (X ↘ Spec (CommRingCat.of K))]
  [Scheme.IsRationalOver (X ↘ Spec (CommRingCat.of K))] [IsIntegral X]

local notation "A" => intersectionBilinForm K X
local notation "P" => Additive (LineBundleClass X)

/-- A nonzero integral Picard class perpendicular to a class of positive square
on a smooth projective rational surface has strictly negative square. -/
theorem intersectionBilinForm_neg_of_orthogonal_of_pos {z x : P} (hz : 0 < A z z)
    (hx : A x z = 0) (hne : x ≠ 0) : A x x < 0 := by
  by_contra! hxx
  let : Module.Free ℤ P := X.free_picard_of_isRationalOver K
  let : Module.Finite ℤ P := X.finite_picard_of_isRationalOver K
  obtain ⟨hQ, hsig, _⟩ := signature_realIntersectionBilinForm_of_isRationalOver K X
  let F := realIntersectionBilinForm K X
  let v (L : P) := (1 : ℝ) ⊗ₜ[ℤ] L
  have hv (L G : P) : F (v L) (v G) = (A L G : ℝ) := by
    rw [realIntersectionBilinForm_tmul]
    simp [intersectionBilinForm_apply]
  have hw : v x = 0 := QuadraticForm.eq_zero_of_polar_eq_zero_of_nonneg hQ hsig.le
    (y := v z) (by rw [LinearMap.BilinMap.toQuadraticMap_apply, hv]; exact_mod_cast hz)
    (by rw [polar_realIntersectionBilinForm, hv, hx, Int.cast_zero, mul_zero])
    (by rw [LinearMap.BilinMap.toQuadraticMap_apply, hv]; exact_mod_cast hxx)
  apply hne
  exact (Module.Flat.tensorProduct_mk_injective ℤ P ℝ) (by
    simpa [v] using hw)

end TauCeti.AlgebraicGeometry.Chow
