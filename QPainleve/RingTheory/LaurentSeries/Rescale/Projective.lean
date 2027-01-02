/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Rescale.Coordinate
public import QPainleve.RingTheory.LaurentSeries.ScalarTower
public import TauCeti.Algebra.Module.ProjectiveLattice
import QPainleve.RingTheory.LaurentSeries.Rescale.Semilinear
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Finite

/-! # Automatic semilinearity for maps bounded on a projective lattice -/

public section

open scoped LaurentSeries PowerSeries
open QPainleve.LaurentSeries TauCeti.LaurentSeries TauCeti

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup N] [Module R N] [Module R⟦X⟧ N]
    [Module R⸨X⸩ N] [IsScalarTower R R⟦X⟧ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    {b : Rˣ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M} {L' : ProjectiveLattice R⟦X⟧ R⸨X⸩ N}

/-- A coefficient-linear map rescaling the coordinate and carrying a projective
lattice into a projective lattice is semilinear on the punctured modules. -/
theorem map_laurentSeries_smul_of_projectiveLattice (e : M →ₗ[R] N)
    (hc : ∀ x, e (coordinate R M x) = (b : R) • coordinate R N (e x))
    (he : Set.MapsTo e L.toSubmodule L'.toSubmodule)
    (r : R⸨X⸩) (x : M) : e (r • x) = rescale b r • e x := by
  refine e.map_laurentSeries_smul_of_mapsTo (b := b) ?_ L.span_eq_top
    (IsAdicComplete.of_finite_projective (Ideal.span {(PowerSeries.X : R⟦X⟧)})
      L'.toSubmodule).toIsHausdorff he r x
  intro w
  rw [← coordinate_apply_eq_X_smul, ← coordinate_apply_eq_X_smul]
  exact hc w

end LinearMap
