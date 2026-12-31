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

section

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] {σ : R →+* S}
    {V U : Submodule R M} {V' U' : Submodule S N}
    (f : M →ₛₗ[σ] N) (hv : V ≤ V'.comap f) (hu : U ≤ U'.comap f)

/-- A semilinear map tests kernel membership against the target denominator. -/
theorem intermediate_ker_mapₛₗ :
    intermediate V U (ker (mapₛₗ f hv hu)) = V ⊓ U'.comap f := by
  rw [← comap_bot, intermediate_comap_mapₛₗ, intermediate_bot, comap_inf, ← inf_assoc,
    inf_eq_left.mpr hv]

/-- The preimage of the range is the sum of the numerator image and
the part of the target denominator lying in the target numerator. -/
theorem intermediate_range_mapₛₗ [RingHomSurjective σ] :
    intermediate V' U' (range (mapₛₗ f hv hu)) = V.map f ⊔ (V' ⊓ U') := by
  have he : mapₛₗ f hv hu = (U.comap V.subtype).mapQ (U'.comap V'.subtype)
      (f.restrict fun _ hx ↦ hv hx) (fun _ hx ↦ hu hx) := by
    ext x
    simp
    rfl
  erw [he, intermediate_def, range_mapQ, LinearMap.range_restrict,
    comap_map_mkQ, Submodule.map_sup, map_comap_subtype, map_comap_subtype,
    inf_eq_right.mpr (map_le_iff_le_comap.mpr hv), sup_comm]

end

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {V U : Submodule R M} {V' U' : Submodule R N}
    (f : M →ₗ[R] N) (hv : V ≤ V'.comap f) (hu : U ≤ U'.comap f)

/-- The preimage of the kernel is cut out by membership in the
target denominator. -/
theorem intermediate_ker_map :
    intermediate V U (ker (Subquotient.map f hv hu)) = V ⊓ U'.comap f := by
  simpa only [mapₛₗ_eq_map] using intermediate_ker_mapₛₗ f hv hu

/-- For an arbitrary pair in the target only the part of its denominator
lying in its numerator contributes to the preimage of the range. -/
theorem intermediate_range_map :
    intermediate V' U' (range (Subquotient.map f hv hu)) = V.map f ⊔ (V' ⊓ U') := by
  simpa only [mapₛₗ_eq_map] using intermediate_range_mapₛₗ f hv hu

end Submodule.Subquotient
