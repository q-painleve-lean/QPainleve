/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
import TauCeti.RingTheory.LaurentSeries.Basic

/-! # Extending projective polynomial lattices to the formal disc -/

public noncomputable section

open scoped PowerSeries LaurentSeries LaurentPolynomial Polynomial

namespace TauCeti.ProjectiveLattice

variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R[X] M]
    [Module R[T;T⁻¹] M] [IsScalarTower R[X] R[T;T⁻¹] M]
    [AddCommGroup V] [Module R[T;T⁻¹] V] [Module R⟦X⟧ V] [Module R⸨X⸩ V]
    [IsScalarTower R[T;T⁻¹] R⸨X⸩ V] [IsScalarTower R⟦X⟧ R⸨X⸩ V]
    {j : M →ₗ[R[T;T⁻¹]] V} (hj : IsBaseChange R⸨X⸩ j)
    (L : ProjectiveLattice R[X] R[T;T⁻¹] M)

local instance : IsScalarTower R[X] R⟦X⟧ R⸨X⸩ :=
  .of_algebraMap_eq fun p ↦ by simp; rfl

local instance : IsLocalization (Algebra.algebraMapSubmonoid R⟦X⟧
    (Submonoid.powers (Polynomial.X : R[X]))) R⸨X⸩ := by
  rw [Algebra.algebraMapSubmonoid_powers]
  simpa [PowerSeries.algebraMap_apply'] using
    (inferInstance : IsLocalization.Away (PowerSeries.X : R⟦X⟧) R⸨X⸩)

/-- The projective lattice on the formal disc obtained by expanding a
polynomial lattice in a Laurent module. -/
def powerSeries : ProjectiveLattice R⟦X⟧ R⸨X⸩ V :=
  letI := Module.compHom V (algebraMap R[X] R⸨X⸩)
  letI := IsScalarTower.of_compHom R[X] R⸨X⸩ V
  letI := IsScalarTower.to₁₂₄ R[X] R[T;T⁻¹] R⸨X⸩ V
  letI := IsScalarTower.to₁₂₄ R[X] R⟦X⟧ R⸨X⸩ V
  L.baseChange R⟦X⟧ (Submonoid.powers Polynomial.X) hj

@[simp] theorem toSubmodule_powerSeries :
    (L.powerSeries hj).toSubmodule = Submodule.span R⟦X⟧ (j '' L) := by
  simp only [powerSeries, toSubmodule_baseChange]

end TauCeti.ProjectiveLattice
