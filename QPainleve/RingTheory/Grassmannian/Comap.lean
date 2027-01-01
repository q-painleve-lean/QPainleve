/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.Basic
import TauCeti.LinearAlgebra.LinearMap.Range

/-! # Grassmannian points under surjections -/

public section

namespace Module.Grassmannian

/-- In a commutative square, the range on top is the inverse image of the
range on the bottom if both give Grassmannian points of the same quotient
rank and the right vertical map is surjective. No condition on the left
vertical map is needed. -/
theorem eq_comap_of_comp_eq {R A B M N : Type*} [CommRing R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {k : ℕ} {P : Grassmannian R M k} {Q : Grassmannian R N k}
    {a : A →ₗ[R] M} {b : B →ₗ[R] N} {u : A →ₗ[R] B} {v : M →ₗ[R] N}
    (hP : P.toSubmodule = LinearMap.range a) (hQ : Q.toSubmodule = LinearMap.range b)
    (h : v ∘ₗ a = b ∘ₗ u) (hv : Function.Surjective v) :
    P = Q.comap v hv := by
  apply eq_of_le
  rw [toSubmodule_comap, hP, hQ]
  exact LinearMap.range_le_comap_range_of_comp_eq h

variable {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {k : ℕ}

/-- A surjection carrying one Grassmannian step into another of the same
corank maps it onto that step. -/
theorem map_le_iff_map_eq_of_surjective (U : Grassmannian R M k) (V : Grassmannian R N k)
    {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    U.toSubmodule.map f ≤ V.toSubmodule ↔ U.toSubmodule.map f = V.toSubmodule := by
  refine ⟨fun h ↦ ?_, Eq.le⟩
  have he : U = V.comap f hf := eq_of_le (by
    rw [toSubmodule_comap]
    exact Submodule.map_le_iff_le_comap.mp h)
  rw [he, toSubmodule_comap, Submodule.map_comap_eq_of_surjective hf]

end Module.Grassmannian
