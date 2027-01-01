/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.Pointwise

/-! # Intersections and images for intertwining linear maps -/

public section

open scoped Pointwise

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

/-- Regularity of a scalar on a submodule can be detected through an
injective operator on the ambient module. -/
theorem Function.Injective.isSMulRegular_of_coe_smul {R M S : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {L : Submodule R M} [SMul S L]
    {t : S} {g : M → M} (hg : Function.Injective g)
    (ht : ∀ x : L, (t • x).val = g x.val) : IsSMulRegular L t :=
  fun x y e ↦ Subtype.ext (hg ((ht x).symm.trans ((congrArg Subtype.val e).trans (ht y))))
