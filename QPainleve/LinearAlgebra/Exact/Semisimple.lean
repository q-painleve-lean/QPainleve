/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.LinearAlgebra.Exact

/-! # Exactness of precomposition for a semisimple target -/

/-- A functional on the image of the second arrow extends to its whole target
when the image has a complement. -/
public theorem Function.Exact.lcomp_of_isSemisimpleModule {R M N P : Type*} (E : Type*)
    [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup E]
    [Module R M] [Module R N] [Module R P] [Module R E] [IsSemisimpleModule R P]
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : Function.Exact f g) :
    Function.Exact (LinearMap.lcomp R E g) (LinearMap.lcomp R E f) := by
  have hr : Function.Exact f g.rangeRestrict := fun x ↦ by
    rw [← h x, Subtype.ext_iff]
    rfl
  intro u
  rw [hr.lcomp_of_surjective (T := R) E g.surjective_rangeRestrict u]
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := IsSemisimpleModule.extension_property (LinearMap.range g).subtype
      (Submodule.injective_subtype _) v
    exact ⟨w, congrArg (fun a ↦ a ∘ₗ g.rangeRestrict) hw⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v.comp (LinearMap.range g).subtype, rfl⟩
