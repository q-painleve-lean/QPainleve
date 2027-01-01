/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.Modification.ProjectiveLattice
public import QPainleve.RingTheory.PowerSeries.ElementaryModification.Basic
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.Ideal.IsAugmentation

/-! # Projective lattice modifications on the formal disc -/

public section

open scoped PowerSeries
open Submodule

variable {R K M : Type*} [CommRing R] [CommRing K] [Algebra R⟦X⟧ K]
    [AddCommGroup M] [Module R M] [Module R⟦X⟧ M] [Module K M]
    [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ K M]

namespace TauCeti.ProjectiveLattice

/-- A projective quotient of the special fiber cuts out a unique projective
lattice with the prescribed underlying coefficient submodule. -/
theorem existsUnique_restrictScalars_eq_of_X_smul_le (L : ProjectiveLattice R⟦X⟧ K M)
    (hK : IsUnit (algebraMap R⟦X⟧ K PowerSeries.X)) {W : Submodule R M}
    (h : W ≤ L.toSubmodule.restrictScalars R)
    (hx : ∀ x ∈ L, (PowerSeries.X : R⟦X⟧) • x ∈ W)
    [Module.Projective R ((L.toSubmodule.restrictScalars R).Subquotient W)] :
    ∃! N : ProjectiveLattice R⟦X⟧ K M, N.toSubmodule.restrictScalars R = W := by
  apply L.existsUnique_restrictScalars_eq_of_smul_le PowerSeries.X_mul_injective _ hK h hx
  rw [← PowerSeries.ker_constantCoeffAlgHom (A := R) (S := R)]
  exact (PowerSeries.constantCoeffAlgHom R).mk_ker_comp_algebraMap_bijective.surjective

end TauCeti.ProjectiveLattice
