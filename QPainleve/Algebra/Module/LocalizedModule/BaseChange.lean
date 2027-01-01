/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.IsTensorProduct

/-! # Cancellation of localization in a scalar extension -/

public section

namespace IsBaseChange

variable {R S M N V : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid V] [Module R V] [Module S V] [IsScalarTower R S V]

private theorem units_lsmul (Q : Type*) [AddCommMonoid Q] [Module R Q] [Module S Q]
    [IsScalarTower R S Q] {D : Submonoid R} (hD : ∀ d : D, IsUnit (algebraMap R S d))
    (d : D) : IsUnit (algebraMap R (Module.End R Q) d) := by
  rw [← (Algebra.lsmul R (A := S) R Q).commutes]
  exact (hD d).map _

/-- Passing to a localization of the source does not change the
universal property of extension of scalars to an algebra where the
denominators are already units. -/
theorem comp_iff_of_isLocalizedModule (D : Submonoid R) (f : M →ₗ[R] N)
    [IsLocalizedModule D f] (g : N →ₗ[R] V)
    (hD : ∀ d : D, IsUnit (algebraMap R S d)) :
    IsBaseChange S (g.comp f) ↔ IsBaseChange S g := by
  constructor
  · intro h
    apply IsBaseChange.of_lift_unique
    intro Q _ _ _ _ k
    refine ⟨h.lift (k.comp f), IsLocalizedModule.ext D f (units_lsmul Q hD) ?_, ?_⟩
    · rw [LinearMap.comp_assoc, h.lift_comp]
    · intro l hl
      apply h.algHom_ext'
      rw [h.lift_comp, ← LinearMap.comp_assoc, hl]
  · intro h
    apply IsBaseChange.of_lift_unique
    intro Q _ _ _ _ k
    obtain ⟨l, hl, huniq⟩ := IsLocalizedModule.is_universal D f k (units_lsmul Q hD)
    refine ⟨h.lift l, ?_, fun u he ↦ h.algHom_ext' _ _ ?_⟩
    · dsimp only
      rw [← LinearMap.comp_assoc, h.lift_comp, hl]
    · rw [h.lift_comp]
      exact huniq _ (by dsimp only; rw [LinearMap.comp_assoc, he])

end IsBaseChange
