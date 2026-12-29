/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.LinearAlgebra.Exact

/-! # Exactness of precomposition by extension from the image -/

public section

section

variable {R T M N P : Type*} (E : Type*)
    [Semiring R] [Semiring T] [AddCommMonoid M] [AddCommGroup N] [AddCommMonoid P] [AddCommMonoid E]
    [Module R M] [Module R N] [Module R P] [Module R E]
    [Module T E] [SMulCommClass R T E] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- Precomposition is exact if linear maps on the image extend to the target. -/
theorem Function.Exact.lcomp_of_extension_property (h : Function.Exact f g)
    (he : ∀ v : LinearMap.range g →ₗ[R] E, ∃ w : P →ₗ[R] E,
      w ∘ₗ (LinearMap.range g).subtype = v) :
    Function.Exact (LinearMap.lcomp T E g) (LinearMap.lcomp T E f) := by
  intro u
  rw [h.rangeRestrict.lcomp_of_surjective (T := T) E g.surjective_rangeRestrict u]
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := he v
    exact ⟨w, LinearMap.ext fun x ↦ LinearMap.congr_fun hw (g.rangeRestrict x)⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v.comp (LinearMap.range g).subtype, rfl⟩

end

variable {R T M N P : Type*} (E : Type*)
    [Ring R] [Semiring T] [AddCommMonoid M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup E]
    [Module R M] [Module R N] [Module R P] [Module R E]
    [Module T E] [SMulCommClass R T E] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- Precomposition is exact when every submodule of the target splits. -/
theorem Function.Exact.lcomp_of_isSemisimpleModule [IsSemisimpleModule R P]
    (h : Function.Exact f g) :
    Function.Exact (LinearMap.lcomp T E g) (LinearMap.lcomp T E f) :=
  h.lcomp_of_extension_property E
    (IsSemisimpleModule.extension_property _ (Submodule.injective_subtype _))
