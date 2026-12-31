/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Group.Action.Pow

/-! # Intersections and images for intertwining linear maps -/

public section

open scoped Pointwise

/-- A semiconjugacy transports every integral translate to the corresponding
translate of the image. -/
theorem Submodule.map_zpow_smul_of_semiconj {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {z : M ≃ₗ[R] M} {w : N ≃ₗ[R] N} {f : M →ₗ[R] N} (hf : Function.Semiconj f z w)
    (k : ℤ) (L : Submodule R M) : (z ^ k • L).map f = w ^ k • L.map f :=
  (smul_map_restrictScalars_of_forall f (w ^ k) (z ^ k)
    (fun x ↦ (TauCeti.apply_zpow_smul (a := z) (b := w) (f := f) hf k x).symm) L).symm

namespace LinearMap

variable {R M N G H : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {f : M →ₗ[R] N}

variable [Monoid G] [DistribMulAction G M] [SMulCommClass G R M]
    [SMulZeroClass H N] {g : G} {h : H} (he : ∀ x, f (g • x) = h • f x)

include he

/-- Translation commutes with intersection with the kernel if the
target operator reflects zero. -/
theorem smul_inf_ker_of_intertwines (hh : ∀ y : N, h • y = 0 → y = 0)
    (P : Submodule R M) : g • (P ⊓ ker f) = g • P ⊓ ker f := by
  rw [Submodule.pointwise_smul_def, Submodule.pointwise_smul_def,
    Submodule.map_inf_eq_map_inf_comap]
  have e : (ker f).comap (DistribSMul.toLinearMap R M g) = ker f := by
    ext x
    change f (g • x) = 0 ↔ f x = 0
    rw [he]
    exact ⟨hh _, fun hx ↦ by rw [hx, smul_zero]⟩
  rw [e]

end LinearMap
