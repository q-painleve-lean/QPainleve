/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.Basic

/-! # Incidence under surjections between ambient modules -/

public section

open scoped Module.Grassmannian

namespace Module.Grassmannian

variable {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {k : ℕ}

/-- A surjection carrying one Grassmannian step into another of the same
corank maps it onto that step. -/
theorem map_le_iff_map_eq_of_surjective (U : G(k, M; R)) (V : G(k, N; R))
    {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    U.toSubmodule.map f ≤ V.toSubmodule ↔ U.toSubmodule.map f = V.toSubmodule := by
  refine ⟨fun h ↦ ?_, Eq.le⟩
  have he : U = V.comap f hf := eq_of_le (by
    rw [toSubmodule_comap]
    exact Submodule.map_le_iff_le_comap.mp h)
  rw [he, toSubmodule_comap, Submodule.map_comap_eq_of_surjective hf]

end Module.Grassmannian
