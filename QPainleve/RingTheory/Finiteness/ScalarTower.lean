/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Basic
public import QPainleve.LinearAlgebra.Span.Basic

/-! # Finite generation of image spans in a square of scalar extensions -/

public section

/-- For two scalar towers from `R` to `B` through `A` and `S`, the `S`-span
of an `A`-linear image of a finitely generated `R`-submodule is finitely generated.
The target needs no chosen `R`-module structure. -/
theorem Submodule.FG.span_image_of_tower {R A S B M N : Type*}
    [Semiring R] [Semiring A] [Semiring S] [Monoid B]
    [SMul R A] [SMul R S] [SMul R B] [MulAction A B] [MulAction S B]
    [IsScalarTower R A B] [IsScalarTower R S B]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module A N] [Module S N] [MulAction B N]
    [IsScalarTower A B N] [IsScalarTower S B N]
    {P : Submodule R M} (hP : P.FG) (f : M →ₗ[A] N) :
    (Submodule.span S (f '' (P : Set M))).FG := by
  obtain ⟨s, hs, rfl⟩ := Submodule.fg_def.mp hP
  rw [Submodule.span_image_span_of_tower (B := B)]
  exact Submodule.fg_span (hs.image f)
