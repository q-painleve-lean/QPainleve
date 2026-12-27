/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.LinearAlgebra.Quotient.Lift

/-!
# Prescribing the image of a cyclic generator
-/

public section

open LinearMap Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A map from a cyclic module with prescribed generator image exists
uniquely precisely when the annihilator kills that image. -/
theorem LinearMap.existsUnique_apply_eq_iff_annihilator_le
    {T : Type*} [AddCommGroup T] [Module R T] {x : M}
    (hx : span R {x} = ⊤) (y : T) :
    (∃! f : M →ₗ[R] T, f x = y) ↔ Module.annihilator R M ≤ ker (toSpanSingleton R T y) := by
  rw [← Submodule.annihilator_top, ← hx, annihilator_span_singleton,
    ← existsUnique_comp_eq_iff_ker_le _ _ (by rw [← range_eq_top, range_toSpanSingleton, hx])]
  apply existsUnique_congr
  intro f
  rw [comp_toSpanSingleton]
  exact (toSpanSingleton_injective R T).eq_iff.symm
