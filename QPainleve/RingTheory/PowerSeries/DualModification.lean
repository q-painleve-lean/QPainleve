/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.ElementaryModification
public import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Dual finite positions over the formal disc

Dualizing reverses the inclusion of the two regular lattices at the marked
point, without changing the multiplicity or requiring a reduced base.
-/

public section

open Module
open scoped PowerSeries

namespace PowerSeries

variable {R U M : Type*} [CommRing R] [AddCommGroup U] [AddCommGroup M]
  [Module R⟦X⟧ U] [Module R⟦X⟧ M] [Module R M] [IsScalarTower R R⟦X⟧ M]
  [Module.Projective R⟦X⟧ M]

/-- At a finite position of multiplicity w, the inclusion of dual lattices
has a quotient of the same rank, again killed by the local parameter. -/
theorem dualMap_elementary {f : U →ₗ[R⟦X⟧] M} (hf : Function.Injective f)
    (h : ∀ y, (X : R⟦X⟧) • y ∈ LinearMap.range f) {w : ℕ}
    (e : Basis (Fin w) R (M ⧸ LinearMap.range f)) :
    Function.Injective f.dualMap ∧
      (∀ l, (X : R⟦X⟧) • l ∈ LinearMap.range f.dualMap) ∧
      Nonempty (Basis (Fin w) R (Dual R⟦X⟧ U ⧸ LinearMap.range f.dualMap)) :=
  LinearMap.dualMap_elementary_of_section (constantCoeffAlgHom R) (x := X)
    (fun _ ↦ by rw [constantCoeffAlgHom_apply, X_dvd_iff]) X_mul_injective hf h e

end PowerSeries
