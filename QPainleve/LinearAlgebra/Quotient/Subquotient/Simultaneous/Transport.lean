/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic

/-! # Transport of simultaneous interpolation along a linear map -/

public section

namespace Submodule.Subquotient

variable {R M N ι : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P Q : ι → Submodule R M} {P' Q' : ι → Submodule R N}

/-- Interpolation descends through a map of pairs that is onto on
each subquotient. Surjectivity on the numerators is not required. -/
theorem surjective_simultaneous_of_map (f : M →ₗ[R] N)
    (hp : ∀ i, P i ≤ (P' i).comap f) (hq : ∀ i, Q i ≤ (Q' i).comap f)
    (hs : ∀ i, P' i ≤ (P i).map f ⊔ Q' i)
    (h : Function.Surjective (simultaneous P Q)) :
    Function.Surjective (simultaneous P' Q') := by
  have he := Function.Surjective.piMap fun i ↦
    (map_surjective_iff f (hp i) (hq i)).mpr (hs i)
  intro y
  obtain ⟨x, hx⟩ := (he.comp h) y
  exact ⟨_, funext fun i ↦ (simultaneous_natural P Q f hp hq x i).trans (congrFun hx i)⟩

end Submodule.Subquotient
