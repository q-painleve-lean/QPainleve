/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Prod.BlockTriangular
public import QPainleve.RingTheory.FittingIdeal.Augmented

/-! # Minors of the two shifted triangular operators -/

public section

open LinearMap Submodule

namespace Module.End

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (a b : R) (C : W →ₗ[R] V)

local notation "T" => blockTriangular (a • (1 : End R V)) (b • (1 : End R W)) C

/-- Subtracting the second scalar embeds the image of the row in
the first summand without changing any of its minors. -/
theorem minorsIdeal_range_blockTriangular_sub_right (k : ℕ) :
    (range (T - b • 1)).minorsIdeal k =
      (range (((a - b) • LinearMap.id).coprod C)).minorsIdeal k := by
  rw [blockTriangular_sub_right, range_comp]
  exact minorsIdeal_map_of_leftInverse (ψ := fst R V W) (fun _ ↦ rfl) _ _

variable {k : ℕ}

/-- The two shifted images have identical minors up to the smaller
block size. This equality holds before reduction modulo the scalar gap. -/
theorem minorsIdeal_range_blockTriangular_sub_eq
    [Module.Finite R V] [Projective R V] [Module.Finite R W] [Projective R W]
    (hv : ∀ p, k ≤ rankAtStalk (R := R) V p) (hw : ∀ p, k ≤ rankAtStalk (R := R) W p) :
    (range (T - a • 1)).minorsIdeal k = (range (T - b • 1)).minorsIdeal k := by
  rw [range_blockTriangular_sub_left, minorsIdeal_range_prod_smul_id _ _ hw,
    minorsIdeal_range_blockTriangular_sub_right, minorsIdeal_range_coprod_smul_id _ _ hv,
    ← neg_sub a b, Ideal.span_singleton_neg]

end Module.End
