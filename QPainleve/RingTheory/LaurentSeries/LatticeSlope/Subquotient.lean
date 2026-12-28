/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Basic
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-! # Lattice slopes on submodules and quotients

The image lattice in a quotient is finite, hence separated over a
Noetherian power series ring. The inverse image along an embedding
spans by localization and is finite by Noetherianity.
-/

public section

open scoped LaurentSeries PowerSeries Pointwise
open TauCeti.LaurentSeries Function Submodule

namespace QPainleve.LaurentSeries.HasLatticeSlope

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {M N : Type*}
    [AddCommGroup M] [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup N] [Module R⟦X⟧ N] [Module R⸨X⸩ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    {F : M → M} {G : N → N} {s : ℚ} {f : M →ₗ[R⸨X⸩] N}

/-- Every horizontal quotient inherits the slope. -/
theorem of_surjective (h : HasLatticeSlope R F s) (hf : Surjective f) (he : Semiconj f F G) :
    HasLatticeSlope R G s := by
  refine h.of_surjective_of_isHausdorff hf he fun P hp _ ↦ ?_
  have := Module.Finite.iff_fg.mpr (hp.map (f.restrictScalars R⟦X⟧))
  exact IsHausdorff.of_le_jacobson _ _ (IsAdicComplete.le_jacobson _)

/-- A submodule of an injective operator inherits the slope when
the operator acts surjectively on that submodule. -/
theorem of_injective (h : HasLatticeSlope R G s) (hf : Injective f) (he : Semiconj f F G)
    (hs : Surjective F) (hi : Injective G) : HasLatticeSlope R F s := by
  obtain ⟨P, m, a, hm, ht, hp, hsp, _, hP⟩ := hasLatticeSlope_iff.mp h
  let g := f.restrictScalars R⟦X⟧
  have hfg : (P.comap g).FG := fg_of_fg_map_injective g hf (hp.of_le (map_comap_le _ _))
  have := Module.Finite.iff_fg.mpr hfg
  refine hasLatticeSlope_iff.mpr ⟨P.comap g, m, a, hm, ht, hfg,
    span_comap_eq_top_of_isLocalization (Submonoid.powers PowerSeries.X) f hsp,
    IsHausdorff.of_le_jacobson _ _ (IsAdicComplete.le_jacobson _), fun i ↦ ?_⟩
  unfold g
  rw [← comap_restrictScalars_units_smul, ← comap_restrictScalars_units_smul]
  change F^[m] '' (f ⁻¹' (↑((unitX : R⸨X⸩ˣ) ^ i • P) : Set N)) =
    f ⁻¹' (↑((unitX : R⸨X⸩ˣ) ^ (i + a) • P) : Set N)
  rw [← hP]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hx, (he.iterate_right m x).symm⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := hs.iterate m x
    rw [Set.mem_preimage, he.iterate_right m] at hx
    obtain ⟨z, hz, heq⟩ := hx
    obtain rfl := hi.iterate m heq
    exact ⟨y, hz, rfl⟩

end QPainleve.LaurentSeries.HasLatticeSlope
