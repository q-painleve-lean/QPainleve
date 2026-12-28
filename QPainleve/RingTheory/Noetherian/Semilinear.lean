/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Defs

/-! # Forward invariance under surjective semilinear endomorphisms -/

public section

open Function

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [IsNoetherian R M]
    {σ : R →+* R} {f : M →ₛₗ[σ] M}

/-- A forward invariant submodule of a Noetherian module is also
backward invariant under a surjective semilinear operator. -/
theorem comap_eq_self_of_mapsTo (hf : Surjective f) {P : Submodule R M}
    (h : Set.MapsTo f P P) : P.comap f = P := by
  have hn (U : Submodule R M) : ¬ U < U.comap f := by
    induction U using WellFoundedGT.induction with
    | _ U ih =>
      intro he
      refine ih _ he (lt_of_le_of_ne (comap_mono he.le) fun e ↦ he.ne ?_)
      exact SetLike.coe_injective (hf.preimage_injective (congrArg SetLike.coe e))
  exact (show P ≤ P.comap f from h).eq_of_not_lt (hn P) |>.symm

/-- A surjective semilinear operator maps any forward invariant
submodule onto itself. No surjectivity of the scalar map is required. -/
theorem image_eq_self_of_mapsTo (hf : Surjective f) {P : Submodule R M}
    (h : Set.MapsTo f P P) : f '' (P : Set M) = P := by
  have he : f ⁻¹' (P : Set M) = P := congrArg SetLike.coe (comap_eq_self_of_mapsTo hf h)
  simpa only [he] using Set.image_preimage_eq (P : Set M) hf

end Submodule

/-- A surjective semilinear endomorphism of a Noetherian module is injective,
even for a non-surjective scalar endomorphism. -/
theorem LinearMap.injective_of_surjective_semilinear {R M : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [IsNoetherian R M] {σ : R →+* R}
    {f : M →ₛₗ[σ] M} (hf : Surjective f) : Injective f := by
  refine (injective_iff_map_eq_zero f.toAddMonoidHom).mpr fun x hx ↦ ?_
  have he := Submodule.comap_eq_self_of_mapsTo hf (P := ⊥) (by
    intro y hy
    exact (congrArg f (show y = 0 from hy)).trans (map_zero f))
  exact (show x ∈ (⊥ : Submodule R M) from he.le hx)
