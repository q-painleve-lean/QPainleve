/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
import TauCeti.Algebra.Module.LinearMap.End

/-!
# Base change of linear forms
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

open TensorProduct

/-- An isomorphism to the base ring evaluates to a unit on the generator of
any frame after extension of scalars. -/
theorem isUnit_eval_one {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {V : Type*} [AddCommMonoid V] [Module R V]
    (e : S ≃ₗ[S] S ⊗[R] V) (p : V ≃ₗ[R] R) :
    IsUnit (baseChange S p.toLinearMap (e 1)) :=
  ((e.trans (LinearEquiv.baseChange R S _ _ p)).trans
    (AlgebraTensorModule.rid R S S)).isUnit_apply_one

/-- Extending an invertible linear evaluation gives an invertible evaluation. -/
theorem bijective_baseChange {R V : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] {p : Module.Dual R V} (hp : Function.Bijective p)
    (S : Type*) [CommSemiring S] [Algebra R S] :
    Function.Bijective (Module.Dual.baseChange S p) :=
  ((LinearEquiv.ofBijective p hp).baseChange R S V R ≪≫ₗ AlgebraTensorModule.rid R S S).bijective

end Module.Dual
