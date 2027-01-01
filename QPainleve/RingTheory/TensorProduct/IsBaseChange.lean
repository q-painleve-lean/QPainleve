/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-! # Composition and cancellation of base change maps -/

public section

open Function LinearMap

/-- In a pushout square, scalar extension can be tested after
restricting the source and target along the parallel sides. -/
theorem LinearMap.isBaseChange_restrictScalars_iff_of_isPushout
    {R S R' S' M N : Type*} [CommSemiring R] [CommSemiring S] [CommRing R'] [CommRing S']
    [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S'] [Algebra R' S']
    [IsScalarTower R S S'] [IsScalarTower R R' S'] [Algebra.IsPushout R R' S S']
    [AddCommGroup M] [Module R M] [Module R' M] [IsScalarTower R R' M]
    [AddCommMonoid N] [Module R N] [Module S N] [Module R' N] [Module S' N]
    [IsScalarTower S S' N] [IsScalarTower R' S' N] [IsScalarTower R S N] [IsScalarTower R R' N]
    (f : M →ₗ[R'] N) :
    IsBaseChange S (f.restrictScalars R) ↔ IsBaseChange S' f :=
  ⟨IsBaseChange.of_restrictScalars (TensorProduct.isBaseChange _ _ _).restrictScalars_of_isPushout,
    fun hf ↦ hf.restrictScalars_of_isPushout⟩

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
