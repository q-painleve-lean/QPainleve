/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree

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

/-- Torsion-freeness can be checked at all maximal ideals. Flatness of each localization
ensures that regular scalars still act injectively after localization. -/
theorem IsTorsionFree.of_localization_maximal {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M]
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      IsTorsionFree (Localization.AtPrime I) (LocalizedModule I.primeCompl M)) :
    IsTorsionFree R M where
  isSMulRegular r hr x y hxy := by
    apply eq_of_localization_maximal (R := R) (fun I _ ↦ LocalizedModule I.primeCompl M)
      (fun I _ ↦ LocalizedModule.mkLinearMap I.primeCompl M)
    intro I hI
    have := h I
    have := IsLocalization.flat (Localization.AtPrime I) I.primeCompl
    have : IsTorsionFree R (LocalizedModule I.primeCompl M) :=
      IsTorsionFree.trans (Localization.AtPrime I)
    apply hr.smul_right_injective (LocalizedModule I.primeCompl M)
    simpa only [map_smul] using congrArg (LocalizedModule.mkLinearMap I.primeCompl M) hxy

end Module
