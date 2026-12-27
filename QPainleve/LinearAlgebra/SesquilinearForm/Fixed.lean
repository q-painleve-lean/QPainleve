/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Annihilator of the differences of an isometry

For a surjective linear map preserving a right-separating form, the right
orthogonal of the differences is the fixed module. The proof does not identify
the space with its algebraic dual, so it applies in infinite rank.
-/

public section

namespace Submodule

variable {R S M V : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module S V]

/-- The right annihilator of the differences of a surjective isometry is
its fixed submodule. No finite-dimensionality or symmetry is required. -/
theorem mem_orthogonalBilin_range_id_sub_iff {σ τ : S →+* R} {B : V →ₛₗ[σ] V →ₛₗ[τ] M}
    (hB : B.SeparatingRight) {T : Module.End S V} (hs : Function.Surjective T)
    (hi : ∀ F G, B (T F) (T G) = B F G) (G : V) :
    G ∈ (LinearMap.range (LinearMap.id - T)).orthogonalBilin B ↔ T G = G := by
  rw [Submodule.mem_orthogonalBilin_range]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, LinearMap.sub_apply, sub_eq_zero]
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply hB
    intro F
    obtain ⟨F, rfl⟩ := hs F
    rw [map_sub, hi, h, sub_self]
  · intro h F
    exact (hi F G).symm.trans (by rw [h])

end Submodule
