/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps

/-! # Annihilators of modules of linear maps -/

public section

/-- Every scalar annihilating the source annihilates its linear maps. -/
theorem Module.annihilator_le_annihilator_linearMap {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] :
    Module.annihilator R M ≤ Module.annihilator R (M →ₗ[R] N) := by
  intro r hr
  rw [Module.mem_annihilator] at hr ⊢
  intro f
  ext x
  rw [LinearMap.smul_apply, ← map_smul, hr, map_zero, LinearMap.zero_apply]
