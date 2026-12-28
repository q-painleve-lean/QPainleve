/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.Basic

/-! # Comparing the image and induced filtrations on the range -/

public section

namespace LinearMap

variable {ι R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] {P : ι → Submodule R M} {Q : ι → Submodule R N}

/-- For a filtered map, the image filtration on its range is contained
in the filtration induced from the target. -/
theorem map_rangeRestrict_le_comap_subtype (f : M →ₗ[R] N) (h : ∀ i, (P i).map f ≤ Q i) :
    (fun i ↦ (P i).map f.rangeRestrict) ≤
      (fun i ↦ (Q i).comap (range f).subtype) :=
  fun i ↦ Submodule.map_le_iff_le_comap.mpr fun _ hx ↦ h i (Submodule.mem_map_of_mem hx)

end LinearMap
