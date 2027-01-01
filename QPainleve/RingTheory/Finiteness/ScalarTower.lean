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
    [Semiring R] [Semiring A] [Semiring S] [Monoid B]
    [SMul R A] [SMul R S] [SMul R B] [MulAction A B] [MulAction S B]
    [IsScalarTower R A B] [IsScalarTower R S B]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module A N] [Module S N] [MulAction B N]
    [IsScalarTower A B N] [IsScalarTower S B N]
    {P : Submodule R M} (hP : P.FG) (f : M →ₗ[A] N) :
    (Submodule.span S (f '' (P : Set M))).FG := by
  obtain ⟨s, hs, rfl⟩ := Submodule.fg_def.mp hP
  refine Submodule.fg_def.mpr ⟨f '' s, hs.image f, le_antisymm
    (Submodule.span_mono (Set.image_mono Submodule.subset_span)) ?_⟩
  refine Submodule.span_le.mpr (Set.image_subset_iff.mpr fun x hx ↦ ?_)
  change f x ∈ Submodule.span S (f '' s)
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have h : f (r • x) = (r • (1 : S)) • f x := by
      rw [← smul_one_smul A r x, map_smul, ← smul_one_smul B (r • (1 : A)),
        ← smul_one_smul B (r • (1 : S)), smul_one_smul A, smul_one_smul S]
    rw [h]
    exact Submodule.smul_mem _ _ hx
