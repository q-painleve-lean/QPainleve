/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Prod

/-! # The image of a pair of maps under a block triangular equivalence -/

public section

open LinearMap

namespace LinearEquiv

variable {R A M N P Q : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] [AddCommGroup Q] [Module R Q]
    (e : M ≃ₗ[R] P) (d : N ≃ₗ[R] Q) (b : M →ₗ[R] Q) (f : A →ₗ[R] M) (g : A →ₗ[R] N)

/-- Composing a pair with a block triangular equivalence performs a row operation. -/
theorem skewProd_comp_prod :
    (e.skewProd d b).toLinearMap.comp (f.prod g) =
      (e.toLinearMap.comp f).prod (d.toLinearMap.comp g + b.comp f) := by
  rfl

/-- If the row operation eliminates the second component, the paired range
is the preimage of the transformed first range on the first axis. -/
theorem range_prod_eq_comap_skewProd (h : d.toLinearMap.comp g + b.comp f = 0) :
    LinearMap.range (f.prod g) =
      ((LinearMap.range (e.toLinearMap.comp f)).prod ⊥).comap (e.skewProd d b).toLinearMap := by
  rw [← Submodule.comap_map_eq_of_injective (e.skewProd d b).injective
    (LinearMap.range (f.prod g)), ← LinearMap.range_comp, skewProd_comp_prod, h,
    ← Submodule.map_inl, ← LinearMap.range_comp]
  rfl

end LinearEquiv
