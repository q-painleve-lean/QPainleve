/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs

/-! # Comparing actions through two scalar towers -/

public section

/-- Two scalar towers through a common monoid identify the action on the image. -/
theorem LinearMap.map_smul_eq_smul_one_smul_of_tower {R A S B M N : Type*}
    [Semiring A] [Monoid S] [Monoid B]
    [SMul R A] [SMul R S] [SMul R B] [MulAction A B] [MulAction S B]
    [IsScalarTower R A B] [IsScalarTower R S B]
    [AddCommMonoid M] [SMul R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module A N] [MulAction S N] [MulAction B N]
    [IsScalarTower A B N] [IsScalarTower S B N]
    (f : M →ₗ[A] N) (r : R) (x : M) : f (r • x) = (r • (1 : S)) • f x := by
  rw [← smul_one_smul A r x, map_smul, ← smul_one_smul B (r • (1 : A)),
    ← smul_one_smul B (r • (1 : S)), smul_one_smul A, smul_one_smul S]
