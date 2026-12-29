/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! # Vanishing in a short exact sequence -/

public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

/-- In a short exact sequence the middle object vanishes precisely when
both end objects vanish. -/
theorem ShortExact.isZero_X₂_iff {C : Type*} [Category* C] [HasZeroMorphisms C]
    {S : ShortComplex C} (h : S.ShortExact) :
    IsZero S.X₂ ↔ IsZero S.X₁ ∧ IsZero S.X₃ := by
  have := h.mono_f
  have := h.epi_g
  exact ⟨fun hz ↦ ⟨hz.of_mono S.f, hz.of_epi S.g⟩,
    fun hz ↦ h.exact.isZero_of_both_isZero hz.1 hz.2⟩

end CategoryTheory.ShortComplex
