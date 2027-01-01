/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.LinearAlgebra.TensorProduct.Prod

/-! # Simultaneous linear equations after scalar extension -/

public section

open scoped TensorProduct

namespace LinearMap

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- After any scalar extension, a pair of equations vanishes exactly
when its two components vanish separately. -/
@[simp]
theorem prod_baseChange_apply_eq_zero_iff (d : M →ₗ[R] N) (a : M →ₗ[R] P)
    (S : Type*) [Semiring S] [Algebra R S] (x : S ⊗[R] M) :
    (d.prod a).baseChange S x = 0 ↔ d.baseChange S x = 0 ∧ a.baseChange S x = 0 := by
  rw [← (TensorProduct.prodRight R S S N P).injective.eq_iff, map_zero,
    baseChange_eq_lTensor, TensorProduct.prodRight_lTensor_prod, Prod.mk_eq_zero,
    ← baseChange_eq_lTensor, ← baseChange_eq_lTensor]

variable (d : M →ₗ[R] N) (a : M →ₗ[R] P) (S : Type*) [Semiring S] [Algebra R S]

/-- Adding an equation only shrinks the kernel, over any test algebra. -/
theorem ker_prod_baseChange_le : ker ((d.prod a).baseChange S) ≤ ker (d.baseChange S) :=
  fun x hx ↦ ((d.prod_baseChange_apply_eq_zero_iff a S x).mp hx).1

/-- Among the old solutions, the inclusion picks out the zeros of the new equation. -/
@[simp↓] theorem mem_range_inclusion_ker_prod_baseChange (x : ker (d.baseChange S)) :
    x ∈ Set.range (Submodule.inclusion (d.ker_prod_baseChange_le a S)) ↔
      a.baseChange S x.val = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ((d.prod_baseChange_apply_eq_zero_iff a S y.val).mp y.property).2
  · exact fun hx ↦ ⟨⟨x.val, (d.prod_baseChange_apply_eq_zero_iff a S x.val).mpr
      ⟨x.property, hx⟩⟩, rfl⟩

/-- If vanishing of the new equation is detected on the image of the solution
map, its addition cuts out exactly the corresponding subset of the image. -/
theorem mem_range_comp_inclusion_ker_prod_baseChange_iff {Y : Type*}
    (e : ker (d.baseChange S) → Y) {A : Y → Prop}
    (ha : ∀ x : ker (d.baseChange S), a.baseChange S x.val = 0 ↔ A (e x)) (y : Y) :
    y ∈ Set.range (e ∘ Submodule.inclusion (d.ker_prod_baseChange_le a S)) ↔
      y ∈ Set.range e ∧ A y := by
  rw [Set.range_comp]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Set.mem_range_self x,
      (ha x).mp ((d.mem_range_inclusion_ker_prod_baseChange a S x).mp hx)⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, (d.mem_range_inclusion_ker_prod_baseChange a S x).mpr ((ha x).mpr hx), rfl⟩

end LinearMap
