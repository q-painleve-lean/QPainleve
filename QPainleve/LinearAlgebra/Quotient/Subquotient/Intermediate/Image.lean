/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.Basic
import all TauCeti.LinearAlgebra.Quotient.Subquotient

/-! # Kernels and images of subquotient maps as intermediate submodules -/

public section

open LinearMap

namespace Submodule.Subquotient

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {V U : Submodule R M} {V' U' : Submodule R N}
    (f : M →ₗ[R] N) (hv : V ≤ V'.comap f) (hu : U ≤ U'.comap f)

/-- A semilinear map of subquotients vanishes exactly when the numerator
maps into the target denominator. -/
@[simp] theorem mapₛₗ_eq_zero_iff {S N : Type*} [Ring S] [AddCommGroup N] [Module S N]
    {σ : R →+* S} {V' U' : Submodule S N} (f : M →ₛₗ[σ] N)
    (hv : V ≤ V'.comap f) (hu : U ≤ U'.comap f) :
    mapₛₗ f hv hu = 0 ↔ V ≤ U'.comap f := by
  rw [← LinearMap.ker_eq_top, ← intermediate_inj, ← comap_bot, intermediate_comap_mapₛₗ,
    intermediate_bot, comap_inf, ← inf_assoc, inf_eq_left.mpr hv, intermediate_top, inf_eq_left]

/-- The preimage of the kernel is cut out by membership in the
target denominator. -/
theorem intermediate_ker_map :
    intermediate V U (ker (Subquotient.map f hv hu)) = V ⊓ U'.comap f := by
  rw [← comap_bot, intermediate_comap_map, intermediate_bot, comap_inf, ← inf_assoc,
    inf_eq_left.mpr hv]

/-- A subquotient map vanishes precisely when the original map takes
the source numerator into the target denominator. -/
@[simp] theorem map_eq_zero_iff :
    map f hv hu = 0 ↔ V.map f ≤ U' := by
  rw [← mapₛₗ_eq_map, mapₛₗ_eq_zero_iff, map_le_iff_le_comap]

/-- The preimage of the range is the image of the source numerator
enlarged by the target denominator. -/
theorem intermediate_range_map (h : U' ≤ V') :
    intermediate V' U' (range (Subquotient.map f hv hu)) = V.map f ⊔ U' := by
  unfold Submodule.Subquotient.map
  erw [intermediate_def, range_mapQ, LinearMap.range_restrict,
    comap_map_mkQ, Submodule.map_sup, map_comap_subtype, map_comap_subtype,
    inf_eq_right.mpr h, inf_eq_right.mpr (map_le_iff_le_comap.mpr hv), sup_comm]

end Submodule.Subquotient
