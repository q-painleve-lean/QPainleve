/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Dual.Transpose

/-!
# Lifting maps along a surjection from the dual

A map from the dual of a reflexive module to a quotient of another dual
lifts to a transpose when its source is projective.
-/

public section

open Module

namespace LinearMap

variable {R M P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid P] [Module R P]
  [IsReflexive R P] [Projective R (Dual R P)]

variable {Q : Type*} [AddCommMonoid Q] [Module R Q]

/-- Lift a linear family of classes of linear forms to the transpose of a map. -/
theorem exists_comp_dualMap_eq_of_surjective (π : Dual R M →ₗ[R] Q)
    (hπ : Function.Surjective π) (g : Dual R P →ₗ[R] Q) :
    ∃ a : M →ₗ[R] P, π ∘ₗ a.dualMap = g := by
  obtain ⟨b, hb⟩ := Module.projective_lifting_property π g hπ
  exact ⟨dualMapEquiv.symm b, by rw [dualMap_dualMapEquiv_symm, hb]⟩

end LinearMap
