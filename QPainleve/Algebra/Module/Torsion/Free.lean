/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.LocalProperties.Submodule

/-! # Torsion-freeness at maximal ideals and vanishing of torsion modules -/

public section

namespace Module

/-- A torsion module that is also torsion-free is trivial, even over a ring with zero divisors. -/
theorem IsTorsion.subsingleton {R M : Type*} [Ring R] [AddCommMonoid M] [Module R M]
    [IsTorsionFree R M] (h : IsTorsion R M) : Subsingleton M := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨r, hr⟩ := @h x
  exact (isRegular_iff_mem_nonZeroDivisors.mpr r.property).smul_eq_zero_iff_right.mp hr

/-- Torsion-freeness over the original ring descends from any family of
localization maps at all maximal ideals. -/
theorem IsTorsionFree.of_localization_maximal {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M]
    (Mₚ : ∀ (I : Ideal R) [I.IsMaximal], Type*)
    [∀ (I : Ideal R) [I.IsMaximal], AddCommMonoid (Mₚ I)]
    [∀ (I : Ideal R) [I.IsMaximal], Module R (Mₚ I)]
    (f : ∀ (I : Ideal R) [I.IsMaximal], M →ₗ[R] Mₚ I)
    [∀ (I : Ideal R) [I.IsMaximal], IsLocalizedModule I.primeCompl (f I)]
    (h : ∀ (I : Ideal R) [I.IsMaximal], IsTorsionFree R (Mₚ I)) :
    IsTorsionFree R M where
  isSMulRegular r hr x y hxy := by
    apply eq_of_localization_maximal Mₚ f
    intro I hI
    have := h I
    apply hr.smul_right_injective (Mₚ I)
    simpa only [map_smul] using congrArg (f I) hxy

end Module
