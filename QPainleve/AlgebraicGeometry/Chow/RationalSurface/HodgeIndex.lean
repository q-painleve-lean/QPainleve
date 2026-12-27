/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic

import TauCeti.LinearAlgebra.BilinearForm.HodgeIndex
import TauCeti.LinearAlgebra.QuadraticForm.LightCone

/-!
# Integral Hodge index inequality for rational surfaces

Extend the Picard pairing to the reals to use its signature. Nondegeneracy and
positive index one force the orthogonal complement of a class of positive square
to be negative definite. The resulting numerical inequality descends to ℤ.
-/

public section

open scoped TensorProduct
open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Chow

universe u

variable (K : Type u) [Field K] [IsAlgClosed K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsProjectiveOver K] [IsIntegral X]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))] [Scheme.IsRationalOver (X ↘ Spec (.of K))]

/-- The integral Hodge index inequality on a smooth projective rational surface.
The reference class need only have nonnegative square. -/
theorem intersectionBilinForm_mul_apply_le_sq_of_isRationalOver
    (a x : Additive (LineBundleClass X)) (ha : 0 ≤ intersectionBilinForm K X a a) :
    intersectionBilinForm K X a a * intersectionBilinForm K X x x ≤
      intersectionBilinForm K X a x ^ 2 := by
  rcases ha.eq_or_lt with he | ha
  · rw [← he, zero_mul]
    exact sq_nonneg _
  let B := realIntersectionBilinForm K X
  let v (z : Additive (LineBundleClass X)) := (1 : ℝ) ⊗ₜ[ℤ] z
  have hv (z w) : B (v z) (v w) = (intersectionBilinForm K X z w : ℝ) := by
    simp [B, v, intersectionBilinForm_apply]
  have ha' : 0 < B.toQuadraticMap (v a) := by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, hv]
    exact_mod_cast ha
  have := X.finite_picard_of_isRationalOver K
  obtain ⟨hQ, hsig, _⟩ := signature_realIntersectionBilinForm_of_isRationalOver K X
  have hperp (z) (hz : B z (v a) = 0) : B z z ≤ 0 := by
    by_contra! h
    have hz' := QuadraticForm.eq_zero_of_polar_eq_zero_of_nonneg hQ hsig.le ha'
      (x := z) (by rw [polar_realIntersectionBilinForm K, hz, mul_zero]) h.le
    rw [hz', map_zero] at h
    exact h.false
  have h := LinearMap.BilinForm.apply_mul_apply_le_sq
    (isSymm_realIntersectionBilinForm K X) ha'.le hperp (v x)
  rw [hv, hv, hv] at h
  exact_mod_cast h

end TauCeti.AlgebraicGeometry.Chow
