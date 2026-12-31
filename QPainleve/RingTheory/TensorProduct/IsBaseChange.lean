/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-! # Cancelling a map with spanning image in a base change -/

public section

open Function LinearMap

/-- If the image of the first map spans, a composite exhibits a base change
precisely when the first map does and the second map is an isomorphism. -/
theorem IsBaseChange.comp_iff_of_span_range_eq_top
    {R S M N P : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] [AddCommMonoid P] [Module R P] [Module S P]
    [IsScalarTower R S P] {f : M →ₗ[R] N} {g : N →ₗ[S] P}
    (hf : Submodule.span S (Set.range f) = ⊤) :
    IsBaseChange S ((g.restrictScalars R).comp f) ↔ IsBaseChange S f ∧ Bijective g := by
  have hs : Surjective (f.liftBaseChange S) := by
    rwa [← range_eq_top, range_liftBaseChange, LinearMap.coe_range]
  rw [IsBaseChange.iff_liftBaseChange_bijective, ← comp_liftBaseChange,
    IsBaseChange.iff_liftBaseChange_bijective, LinearMap.coe_comp]
  exact ⟨fun h ↦ ⟨⟨h.1.of_comp, hs⟩, h.1.of_comp_right hs, h.2.of_comp⟩,
    fun h ↦ h.2.comp h.1⟩
