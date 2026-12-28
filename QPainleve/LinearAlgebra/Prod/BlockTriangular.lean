/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Prod.Shear

/-! # Kernels and ranges of shifted triangular block maps -/

public section

open LinearMap

namespace Module

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (a b : R) (C : W →ₗ[R] V)

local notation "T" => End.blockTriangular (a • (1 : End R V)) (b • (1 : End R W)) C

namespace End

/-- The lower bound for the exchanged step is the column (C,b−a). -/
theorem range_blockTriangular_sub_left :
    range (T - a • 1) = range (C.prod ((b - a) • LinearMap.id)) := by
  have he : T - a • 1 = C.prod ((b - a) • LinearMap.id) ∘ₗ snd R V W := by
    ext x <;> simp [sub_smul]
  rw [he, range_comp_of_range_eq_top _ Submodule.range_snd]

/-- The shifted endomorphism factors through the row and the first inclusion. -/
theorem blockTriangular_sub_right :
    T - b • 1 = inl R V W ∘ₗ (((a - b) • LinearMap.id).coprod C) := by
  ext x <;> simp [sub_smul]

/-- The upper bound for the exchanged step is the kernel of (a−b,C). -/
theorem ker_blockTriangular_sub_right :
    ker (T - b • 1) = ker (((a - b) • LinearMap.id).coprod C) := by
  rw [blockTriangular_sub_right, ker_comp_of_ker_eq_bot _ (by simp)]

theorem range_blockTriangular_sub_right_of_row
    (hs : Function.Surjective (((a - b) • LinearMap.id).coprod C)) :
    range (T - b • 1) = ker (snd R V W) := by
  rw [blockTriangular_sub_right, range_comp_of_range_eq_top _ (range_eq_top.mpr hs),
    range_inl, ker_snd]

end End

end Module
