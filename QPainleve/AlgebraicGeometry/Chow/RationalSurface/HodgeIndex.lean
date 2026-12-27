/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Orthogonal

import TauCeti.LinearAlgebra.BilinearForm.HodgeIndex

/-!
# Integral Hodge index inequality for rational surfaces

The intersection pairing is negative definite on the orthogonal complement
of a class of positive square. Apply the bilinear Hodge inequality directly
over the integers, with a separate argument for square zero.
-/

public section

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
  refine LinearMap.BilinForm.apply_mul_apply_le_sq
    (isSymm_intersectionBilinForm K X) ha.le (fun d hd ↦ ?_) x
  by_cases h : d = 0
  · simp [h]
  · exact (intersectionBilinForm_neg_of_orthogonal_of_pos K X ha hd h).le

end TauCeti.AlgebraicGeometry.Chow
