/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.Patching.Polynomial

/-! # Extending projective polynomial lattices to the formal disc -/

public noncomputable section

open scoped PowerSeries LaurentSeries LaurentPolynomial Polynomial TensorProduct

namespace TauCeti.ProjectiveLattice

variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R[X] M]
    [Module R[T;T⁻¹] M] [IsScalarTower R[X] R[T;T⁻¹] M]
    [AddCommGroup V] [Module R[T;T⁻¹] V] [Module R⟦X⟧ V] [Module R⸨X⸩ V]
    [IsScalarTower R[T;T⁻¹] R⸨X⸩ V] [IsScalarTower R⟦X⟧ R⸨X⸩ V]
    {j : M →ₗ[R[T;T⁻¹]] V} (hj : IsBaseChange R⸨X⸩ j)
    (L : ProjectiveLattice R[X] R[T;T⁻¹] M)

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

@[simp] theorem mem_powerSeries (x : V) :
    x ∈ L.powerSeries hj ↔ x ∈ Submodule.span R⟦X⟧ (j '' L) := by
  change x ∈ (L.powerSeries hj).toSubmodule ↔ _
  rw [toSubmodule_powerSeries]

/-- The power series expansion of a polynomial lattice realizes base change
from `R[X]` to `R⟦X⟧`. -/
def powerSeriesEquiv :
    R⟦X⟧ ⊗[R[X]] L.toSubmodule ≃ₗ[R⟦X⟧] (L.powerSeries hj).toSubmodule :=
  letI := Module.compHom V (algebraMap R[X] R⸨X⸩)
  letI := IsScalarTower.of_compHom R[X] R⸨X⸩ V
  letI := IsScalarTower.to₁₂₄ R[X] R[T;T⁻¹] R⸨X⸩ V
  letI := IsScalarTower.to₁₂₄ R[X] R⟦X⟧ R⸨X⸩ V
  L.baseChangeEquiv R⟦X⟧ (Submonoid.powers Polynomial.X) hj

@[simp] theorem powerSeriesEquiv_tmul (b : R⟦X⟧) (x : L.toSubmodule) :
    (L.powerSeriesEquiv hj (b ⊗ₜ x) : V) = b • j x := by
  let := Module.compHom V (algebraMap R[X] R⸨X⸩)
  let := IsScalarTower.of_compHom R[X] R⸨X⸩ V
  let := IsScalarTower.to₁₂₄ R[X] R[T;T⁻¹] R⸨X⸩ V
  let := IsScalarTower.to₁₂₄ R[X] R⟦X⟧ R⸨X⸩ V
  exact L.baseChangeEquiv_tmul (Submonoid.powers Polynomial.X) hj b x

end TauCeti.ProjectiveLattice
