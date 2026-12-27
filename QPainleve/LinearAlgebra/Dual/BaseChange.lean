/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Lifting linear forms after a surjective base change
-/

public section

open Module

namespace Module.Dual

/-- Linear forms on an extension of a projective module lift across
any surjection of coefficient rings. -/
theorem baseChange_surjective_of_surjective {R S M : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [Projective R M]
    (hs : Function.Surjective (algebraMap R S)) :
    Function.Surjective (baseChange S (R := R) (V := M)) := by
  intro f
  obtain ⟨g, hg⟩ := projective_lifting_property (Algebra.linearMap R S)
    ((LinearMap.liftBaseChangeEquiv S).symm f) hs
  refine ⟨g, (LinearMap.liftBaseChangeEquiv S).symm.injective ?_⟩
  rw [← hg]
  ext x
  simp [Algebra.smul_def]

end Module.Dual
