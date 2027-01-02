/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Polynomial.Punctured
public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.RingTheory.Patching.Polynomial
import TauCeti.RingTheory.TensorProduct.IsBaseChange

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

section PuncturedCompletionLattice

open Polynomial AdicCompletion Submodule QPainleve

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion
  Polynomial.isScalarTower_powerSeriesModuleAdicCompletion

variable {R U W : Type*} [CommRing R] [AddCommGroup U] [Module R[X] U]
    [AddCommGroup W] [Module R[X] W]

local notation "I" => Ideal.span (singleton (X : R[X]) : Set R[X])
local notation "C" => AdicCompletion I U
local notation "V" => puncturedCompletion R U
local notation "g" => TensorProduct.mk R⟦X⟧ R⸨X⸩ C 1
local notation "p" => (PowerSeries.X : R⟦X⟧)

namespace QPainleve

variable [Module.Finite R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) U)]
    [Module.Projective R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) U)]

private def mkOneRangeEquiv : C ≃ₗ[R⟦X⟧] LinearMap.range (g) :=
  LinearEquiv.ofInjective (g)
    (IsLocalizedModule.injective_of_isSMulRegular_powers (r := p) (g)
      (Module.Flat.isSMulRegular_of_nonZeroDivisors MvPowerSeries.X_mem_nonZeroDivisors))

variable (R U) in
/-- The projective lattice on the punctured disc defined by the
completed model. Projectivity is only required after completion. -/
def puncturedCompletionLattice : TauCeti.ProjectiveLattice R⟦X⟧ R⸨X⸩ V where
  toSubmodule := LinearMap.range (g)
  fg := Submodule.fg_range _
  projective := Module.Projective.of_equiv (mkOneRangeEquiv (R := R) (U := U))
  span_eq_top := by
    rw [LinearMap.coe_range]
    exact (TensorProduct.isBaseChange R⟦X⟧ C R⸨X⸩).span_range_eq_top

@[simp] theorem toSubmodule_puncturedCompletionLattice :
    (puncturedCompletionLattice R U).toSubmodule = LinearMap.range (g) := by rfl

@[simp] theorem mem_puncturedCompletionLattice (x : V) :
    x ∈ puncturedCompletionLattice R U ↔ x ∈ LinearMap.range (g) := by
  rw [← TauCeti.ProjectiveLattice.mem_toSubmodule, toSubmodule_puncturedCompletionLattice]

variable (R U) in
/-- The canonical power-series-linear equivalence from the completed model
onto its punctured completion lattice. -/
def puncturedCompletionLatticeEquiv :
    AdicCompletion (Ideal.span {(X : R[X])}) U ≃ₗ[R⟦X⟧]
      (puncturedCompletionLattice R U).toSubmodule :=
  mkOneRangeEquiv (R := R) (U := U)

@[simp] theorem puncturedCompletionLatticeEquiv_apply (x : C) :
    (puncturedCompletionLatticeEquiv R U x : V) = 1 ⊗ₜ[R⟦X⟧] x := (rfl)

end QPainleve

namespace LinearMap

variable (f : U →ₗ[R[X]] W) [IsLocalizedModule (Submonoid.powers (X : R[X])) f]
    [Module.Finite R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) U)]
    [Module.Projective R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) U)]

/-- Membership in the projective lattice is detected on the original
model, even when the map to the completion has a kernel. -/
@[simp↓] theorem puncturedExpansion_mem_puncturedCompletionLattice (x : W) :
    puncturedExpansion f x ∈ puncturedCompletionLattice R U ↔ x ∈ LinearMap.range f := by
  rw [QPainleve.mem_puncturedCompletionLattice]
  exact SetLike.ext_iff.mp (comap_range_puncturedExpansion f) x

end LinearMap

end PuncturedCompletionLattice
