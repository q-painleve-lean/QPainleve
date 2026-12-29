/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.LinearAlgebra.Exact

/-! # Exactness of precomposition for a complemented image -/

public section

variable {R T M N P : Type*} (E : Type*)
    [Ring R] [Semiring T] [AddCommMonoid M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup E]
    [Module R M] [Module R N] [Module R P] [Module R E]
    [Module T E] [SMulCommClass R T E] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- A functional on the image of the second arrow extends to its whole target
when the image has a complement. -/
theorem Function.Exact.lcomp_of_isCompl_range (h : Function.Exact f g)
    {Q : Submodule R P} (hc : IsCompl (LinearMap.range g) Q) :
    Function.Exact (LinearMap.lcomp T E g) (LinearMap.lcomp T E f) := by
  intro u
  rw [h.rangeRestrict.lcomp_of_surjective (T := T) E g.surjective_rangeRestrict u]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v.comp ((LinearMap.range g).projectionOnto Q hc), ?_⟩
    ext x
    exact congrArg v (Submodule.projectionOnto_apply_left hc (g.rangeRestrict x))
  · rintro ⟨v, rfl⟩
    exact ⟨v.comp (LinearMap.range g).subtype, rfl⟩

/-- Precomposition is exact when every submodule of the target splits. -/
theorem Function.Exact.lcomp_of_isSemisimpleModule [IsSemisimpleModule R P]
    (h : Function.Exact f g) :
    Function.Exact (LinearMap.lcomp T E g) (LinearMap.lcomp T E f) := by
  obtain ⟨_, hc⟩ := exists_isCompl (LinearMap.range g)
  exact h.lcomp_of_isCompl_range E hc
