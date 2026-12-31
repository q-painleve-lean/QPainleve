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
theorem Submodule.map_zpow_smul_of_semiconj {R M N G H : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [Group G] [Group H] [DistribMulAction G M] [SMulCommClass G R M]
    [DistribMulAction H N] [SMulCommClass H R N]
    {g : G} {h : H} {f : M →ₗ[R] N} (he : ∀ x, f (g • x) = h • f x)
    (k : ℤ) (L : Submodule R M) : (g ^ k • L).map f = h ^ k • L.map f :=
  (smul_map_restrictScalars_of_forall f (h ^ k) (g ^ k)
    (fun x ↦ (TauCeti.apply_zpow_smul (a := g) (b := h) (f := f) he k x).symm) L).symm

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
