/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.Basic
import TauCeti.LinearAlgebra.LinearMap.Range

/-! # Inverse images of Grassmannian points presented as ranges -/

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

/-- For a surjection and equal quotient ranks, one inclusion already
identifies the image with the entire target step. -/
theorem map_toSubmodule_le_iff_eq_of_surjective {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {k : ℕ} (P : Grassmannian R M k) (Q : Grassmannian R N k)
    {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    P.toSubmodule.map f ≤ Q.toSubmodule ↔ P.toSubmodule.map f = Q.toSubmodule := by
  refine ⟨fun h ↦ ?_, Eq.le⟩
  have he : P = Q.comap f hf := eq_of_le (by
    rw [toSubmodule_comap]
    exact Submodule.map_le_iff_le_comap.mp h)
  rw [he, toSubmodule_comap, Submodule.map_comap_eq_of_surjective hf]

end Module.Grassmannian
