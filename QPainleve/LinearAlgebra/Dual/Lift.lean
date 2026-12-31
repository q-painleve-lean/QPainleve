/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.LinearAlgebra.Dual.Transpose

/-!
# Lifting maps along a surjection from the dual

A map from the dual of a reflexive module to a quotient of another dual
lifts to a transpose when its source is projective.
-/

public section

open Module

namespace LinearMap

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
  [IsReflexive R P] [Projective R (Dual R P)]

/-- A map factors through `d` exactly when every linear form on its
target pulls back into the image of the transpose of `d`. -/
theorem exists_comp_eq_iff_range_dualMap_le (d : M →ₗ[R] N) (a : M →ₗ[R] P) :
    (∃ b : N →ₗ[R] P, b ∘ₗ d = a) ↔ range a.dualMap ≤ range d.dualMap := by
  constructor
  · rintro ⟨b, rfl⟩
    rw [← dualMap_comp_dualMap]
    exact range_comp_le_range _ _
  · intro h
    obtain ⟨b, hb⟩ := TauCeti.exists_comp_eq_of_range_le h
    refine ⟨dualMapEquiv.symm b, dualMapEquiv.injective ?_⟩
    rw [dualMapEquiv_apply, dualMapEquiv_apply, ← dualMap_comp_dualMap,
      dualMap_dualMapEquiv_symm]
    exact hb

variable {Q : Type*} [AddCommMonoid Q] [Module R Q]

/-- Lift a linear family of classes of linear forms to the transpose of a map. -/
theorem exists_comp_dualMap_eq_of_surjective (π : Dual R M →ₗ[R] Q)
    (hπ : Function.Surjective π) (g : Dual R P →ₗ[R] Q) :
    ∃ a : M →ₗ[R] P, π ∘ₗ a.dualMap = g := by
  obtain ⟨b, hb⟩ := Module.projective_lifting_property π g hπ
  exact ⟨dualMapEquiv.symm b, by rw [dualMap_dualMapEquiv_symm, hb]⟩

end LinearMap
