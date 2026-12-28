/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.Basic

/-! # Kernels and images of subquotient maps as intermediate submodules -/

public section

open LinearMap

namespace Submodule.Subquotient

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {V U : Submodule R M} {V' U' : Submodule R N}
    (f : M →ₗ[R] N) (hv : V ≤ V'.comap f) (hu : U ≤ U'.comap f)

/-- The preimage of the kernel is cut out by membership in the
target denominator. -/
theorem intermediate_ker_map :
    intermediate V U (ker (Subquotient.map f hv hu)) = V ⊓ U'.comap f := by
  ext x
  simp only [mem_intermediate_iff, mem_ker, map_mk, mk_eq_zero_iff, mem_inf, mem_comap]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h⟩⟩

/-- The preimage of the range is the image of the source numerator
enlarged by the target denominator. -/
theorem intermediate_range_map (h : U' ≤ V') :
    intermediate V' U' (range (Subquotient.map f hv hu)) = V.map f ⊔ U' := by
  ext y
  rw [mem_intermediate_iff, mem_sup]
  constructor
  · rintro ⟨hy, x, hx⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
    rw [map_mk, mk_eq_mk_iff] at hx
    exact ⟨f x, ⟨x, x.property, rfl⟩, y - f x, by simpa using U'.neg_mem hx,
      add_sub_cancel _ _⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, z, hz, rfl⟩
    refine ⟨V'.add_mem (hv hx) (h hz), Quotient.mk (⟨x, hx⟩ : V), ?_⟩
    rw [map_mk, mk_eq_mk_iff]
    change f x - (f x + z) ∈ U'
    simpa using U'.neg_mem hz

end Submodule.Subquotient
