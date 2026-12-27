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

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A relation on a generator of a left module annihilates the entire module
when the ideal of relations is two-sided. -/
theorem LinearMap.ker_toSpanSingleton_of_span_eq_top {x : M}
    [Ideal.IsTwoSided (ker (toSpanSingleton R M x))] (hx : span R {x} = ⊤) :
    ker (toSpanSingleton R M x) = Module.annihilator R M := by
  ext r
  rw [Module.mem_annihilator]
  refine ⟨fun h y ↦ ?_, fun h ↦ mem_ker.mpr (h x)⟩
  obtain ⟨s, rfl⟩ := (span_singleton_eq_top_iff R x).mp hx y
  rw [smul_smul]
  exact mem_ker.mp (Ideal.mul_mem_right s _ h)

variable {A P : Type*} [Ring A] [AddCommGroup P] [Module A P] {x : P}

/-- For arbitrary rings a map on a cyclic module is determined by the image of
the generator, subject to all left relations on that generator. -/
theorem LinearMap.existsUnique_apply_eq_iff_ker_toSpanSingleton_le
    {T : Type*} [AddCommGroup T] [Module A T] (hx : span A {x} = ⊤) (y : T) :
    (∃! f : P →ₗ[A] T, f x = y) ↔ ker (toSpanSingleton A P x) ≤ ker (toSpanSingleton A T y) := by
  rw [← existsUnique_comp_eq_iff_ker_le _ _ (by rw [← range_eq_top, range_toSpanSingleton, hx])]
  apply existsUnique_congr
  intro f
  rw [comp_toSpanSingleton]
  exact (toSpanSingleton_injective A T).eq_iff.symm

/-- For a two-sided relation ideal, prescribing the image of a cyclic generator
is equivalent to asking the annihilator of the module to kill that image. -/
theorem LinearMap.existsUnique_apply_eq_iff_annihilator_le
    {T : Type*} [AddCommGroup T] [Module A T] [Ideal.IsTwoSided (ker (toSpanSingleton A P x))]
    (hx : span A {x} = ⊤) (y : T) :
    (∃! f : P →ₗ[A] T, f x = y) ↔ Module.annihilator A P ≤ ker (toSpanSingleton A T y) := by
  rw [existsUnique_apply_eq_iff_ker_toSpanSingleton_le hx, ker_toSpanSingleton_of_span_eq_top hx]
