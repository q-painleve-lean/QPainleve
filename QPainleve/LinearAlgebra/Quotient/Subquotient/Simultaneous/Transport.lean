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

/-- Simultaneous restriction is onto precisely when arbitrary representatives
in the individual numerators can be interpolated by a common representative.
No ordering between the two families is required. -/
theorem surjective_simultaneous_iff_exists :
    Function.Surjective (simultaneous P Q) ↔
      ∀ y : ι → M, (∀ i, y i ∈ P i) → ∃ x ∈ ⨅ i, P i, ∀ i, x - y i ∈ Q i := by
  rw [← surjective_restriction_iff]
  constructor
  · intro h y hy
    obtain ⟨x, hx⟩ := h (fun i ↦ Quotient.mk (⟨y i, hy i⟩ : P i))
    refine ⟨x.val, x.prop, fun i ↦ ?_⟩
    have hi := congrFun hx i
    rwa [restriction_apply, mk_eq_mk_iff] at hi
  · intro h y
    choose z hz using fun i ↦ Quotient.mk_surjective _ (y i)
    obtain ⟨x, hx, he⟩ := h (fun i ↦ (z i).val) fun i ↦ (z i).prop
    refine ⟨⟨x, hx⟩, funext fun i ↦ ?_⟩
    rw [restriction_apply, ← hz, mk_eq_mk_iff]
    exact he i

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
