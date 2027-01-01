/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Basic

/-! # Finite generation of image spans in a square of scalar extensions -/

public section

/-- For two scalar towers from `R` to `B` through `A` and `S`, the `S`-span
of an `A`-linear image of a finitely generated `R`-submodule is finitely generated.
The target needs no chosen `R`-module structure. -/
theorem Submodule.FG.span_image_of_tower {R A S B M N : Type*}
    [CommSemiring R] [CommSemiring A] [CommSemiring S] [Semiring B]
    [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
    [IsScalarTower R A B] [IsScalarTower R S B]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module A N] [Module S N] [Module B N]
    [IsScalarTower A B N] [IsScalarTower S B N]
    {P : Submodule R M} (hP : P.FG) (f : M →ₗ[A] N) :
    (Submodule.span S (f '' (P : Set M))).FG := by
  let := Module.compHom N (algebraMap R S)
  have := IsScalarTower.of_compHom R S N
  have := IsScalarTower.to₁₃₄ R S B N
  have := IsScalarTower.to₁₂₄ R A B N
  exact (hP.map (f.restrictScalars R)).span
