/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.Basic

/-! # Minors of a transpose and the dual of a column -/

public section

open Module Submodule

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)

/-- The dual map has all minors of the original map. -/
theorem minorsIdeal_range_le_dualMap (k : ℕ) :
    (range f).minorsIdeal k ≤ (range f.dualMap).minorsIdeal k := by
  refine minorsIdeal_le_iff.mpr fun g v hv ↦ ?_
  choose x hx using hv
  obtain rfl : v = fun i ↦ f (x i) := (funext hx).symm
  rw [← Matrix.det_transpose]
  exact det_mem_minorsIdeal (fun i ↦ Dual.eval R M (x i))
    (v := fun j ↦ f.dualMap (g j)) (fun _ ↦ mem_range_self f.dualMap _)

/-- Reflexivity of the source suffices for equality of all determinantal
ideals with those of the dual map. -/
@[simp] theorem minorsIdeal_range_dualMap [IsReflexive R M] (k : ℕ) :
    (range f.dualMap).minorsIdeal k = (range f).minorsIdeal k := by
  refine le_antisymm ?_ (f.minorsIdeal_range_le_dualMap k)
  refine minorsIdeal_le_iff.mpr fun g v hv ↦ ?_
  choose x hx using hv
  choose y hy using fun i ↦ (bijective_dual_eval R M).surjective (g i)
  obtain rfl : v = fun i ↦ f.dualMap (x i) := (funext hx).symm
  obtain rfl : g = fun i ↦ Dual.eval R M (y i) := (funext hy).symm
  rw [← Matrix.det_transpose]
  exact det_mem_minorsIdeal x (v := fun i ↦ f (y i)) (fun _ ↦ mem_range_self f _)

end LinearMap
