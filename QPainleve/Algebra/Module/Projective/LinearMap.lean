/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Projective

/-! # Projectivity of modules of linear maps -/

public section

/-- Linear maps from a finitely generated projective module into any projective
module form a projective module over a commutative semiring. -/
instance Module.Projective.linearMap {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [Module.Finite R M] [Module.Projective R M] [Module.Projective R N] :
    Module.Projective R (M →ₗ[R] N) :=
  Module.Projective.of_equiv (dualTensorHomEquiv R M N)
