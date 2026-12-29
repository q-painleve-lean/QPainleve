/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic

/-! # Pairings between simple modules -/

/-- Evaluation at any nonzero vector detects functionals on a simple module.
Consequently a nonzero pairing of simple modules with simple
values identifies the first module with the dual of the second. -/
public theorem LinearMap.bijective_of_ne_zero_of_isSimpleModule
    {R M N E : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup E]
    [Module R M] [Module R N] [Module R E] [IsSimpleModule R M] [IsSimpleModule R N]
    [IsSimpleModule R E] {b : M →ₗ[R] N →ₗ[R] E} (h : b ≠ 0) :
    Function.Bijective b := by
  obtain ⟨x, hb⟩ : ∃ x, b.flip x ≠ 0 := by
    by_contra! hz
    exact h (LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun (hz x) y)
  have hx : x ≠ 0 := fun h ↦ hb (h ▸ map_zero b.flip)
  have he : Function.Injective (fun f : N →ₗ[R] E ↦ f x) := by
    intro f g hfg
    exact LinearMap.ext_on (IsSimpleModule.span_singleton_eq_top R hx) (Set.eqOn_singleton.mpr hfg)
  exact Function.Bijective.of_comp_left (f := fun f : N →ₗ[R] E ↦ f x)
    (LinearMap.bijective_of_ne_zero hb) he
