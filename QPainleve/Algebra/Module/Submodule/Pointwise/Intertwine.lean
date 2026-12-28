/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.Submodule.Ker

/-! # Intersections and images for intertwining linear maps -/

public section

open scoped Pointwise

namespace LinearMap

variable {R M N G H : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {f : M →ₗ[R] N}


variable [Monoid G] [DistribMulAction G M] [SMulCommClass G R M]
    [Monoid H] [DistribMulAction H N] {g : G} {h : H} (he : ∀ x, f (g • x) = h • f x)

include he

/-- An intertwiner takes translates to translates of the image. -/
theorem map_smul_of_intertwines [SMulCommClass H R N] (P : Submodule R M) :
    (g • P).map f = h • P.map f := by
  rw [Submodule.pointwise_smul_def, Submodule.pointwise_smul_def,
    ← Submodule.map_comp, ← Submodule.map_comp]
  exact congrArg (fun u : M →ₗ[R] N ↦ P.map u) (LinearMap.ext he)

/-- Translation commutes with intersection with the kernel if the
target operator reflects zero. -/
theorem smul_inf_ker_of_intertwines (hh : Function.Injective (h • · : N → N))
    (P : Submodule R M) : g • (P ⊓ ker f) = g • P ⊓ ker f := by
  rw [Submodule.pointwise_smul_def, Submodule.pointwise_smul_def,
    Submodule.map_inf_eq_map_inf_comap]
  have e : (ker f).comap (DistribSMul.toLinearMap R M g) = ker f := by
    ext x
    change f (g • x) = 0 ↔ f x = 0
    rw [he, ← hh.eq_iff (a := f x) (b := 0)]
    simp only [smul_zero]
  rw [e]

end LinearMap
