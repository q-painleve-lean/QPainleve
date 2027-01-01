/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct

/-! # Scalar extension in a commutative square of modules -/

public section

namespace IsBaseChange

variable {R S A B M N P Q : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring A]
    [CommSemiring B] [Algebra R S] [Algebra R A] [Algebra S B] [Algebra A B]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P]
    [AddCommMonoid Q] [Module S Q] [Module A Q] [Module B Q]
    [IsScalarTower S B Q] [IsScalarTower A B Q]
    {f : M →ₗ[R] N} {p : M →ₗ[R] P} {q : N →ₗ[S] Q} {g : P →ₗ[A] Q}

/-- In a commutative square with top map `f`, bottom map `g` and vertical
maps `p` and `q`, if `f`, `p` and `q` exhibit scalar extension, so does `g`.
The square of scalars need not be a pushout. -/
theorem of_commSq (hf : IsBaseChange S f) (hp : IsBaseChange A p) (hq : IsBaseChange B q)
    (h : ∀ r, algebraMap A B (algebraMap R A r) = algebraMap S B (algebraMap R S r))
    (he : ∀ m, g (p m) = q (f m)) : IsBaseChange B g := by
  let := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R A B := .of_algebraMap_eq fun r ↦ (h r).symm
  let := Module.compHom Q (algebraMap R B)
  have := IsScalarTower.of_compHom R B Q
  have := IsScalarTower.to₁₂₄ R S B Q
  have := IsScalarTower.to₁₂₄ R A B Q
  apply hp.of_comp
  rw [show (g.restrictScalars R).comp p = (q.restrictScalars R).comp f from LinearMap.ext he]
  exact hf.comp hq

end IsBaseChange
