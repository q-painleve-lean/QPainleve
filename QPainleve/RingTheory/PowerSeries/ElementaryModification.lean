/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.Modification.Section
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.Ideal.IsAugmentation

/-!
# Lattice modifications on a formal disc

A relatively finite projective change supported on an arbitrary thickening
of the formal origin preserves finite projectivity and has bounded support.
-/

public section

open scoped PowerSeries Pointwise

namespace PowerSeries

open Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [IsScalarTower R R⟦X⟧ M]

/-- Lattice changes supported on any thickening of the origin with finite
projective quotient give finite projective modifications on the disc. -/
theorem finite_projective_of_le {N L : Submodule R⟦X⟧ M} (h : N ≤ L) {k : ℕ}
    [Module.Finite R⟦X⟧ L] [Module.Projective R⟦X⟧ L]
    [Module.Projective R (L ⧸ N.comap L.subtype)]
    (ht : (X : R⟦X⟧) ^ k • L ≤ N) :
    Module.Finite R⟦X⟧ N ∧ Module.Projective R⟦X⟧ N ∧
      IsModificationAlong (Ideal.span {(X : R⟦X⟧)}) L N := by
  have hb (x : M) (hx : x ∈ L) : (X : R⟦X⟧) ^ k • x ∈ N :=
    Submodule.map_le_iff_le_comap.mp ht hx
  obtain ⟨hf, hp⟩ := finite_projective_of_le_section h X_mul_injective (by
    rw [← ker_constantCoeffAlgHom (A := R) (S := R)]
    exact (constantCoeffAlgHom R).mk_ker_comp_algebraMap_bijective.surjective)
      (fun x hx ↦ ⟨k, hb x hx⟩)
  exact ⟨hf, hp, isModificationAlong_span_singleton_iff.mpr
    ⟨k, hb, fun x hx ↦ L.smul_mem _ (h hx)⟩⟩

end PowerSeries
