/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic
public import TauCeti.Algebra.Module.ProjectiveLattice
import QPainleve.RingTheory.LaurentSeries.Polynomial.Projective
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Recovery

/-! # The formal chart of a vector bundle is a finite projective lattice -/

public noncomputable section

open scoped PowerSeries LaurentSeries TensorProduct
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A, 0) ⊓ D(A, 1)
attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

variable {M : (projectiveLine R).Modules}
    (hM : isFiniteLocallyFree (projectiveLine R) M) (i : Fin 2)

/-- At each end, the regular sections of a vector bundle form a finite
projective polynomial lattice inside the torus sections. -/
def chartPolynomialLattice :
    letI := chartPolynomialModule R Γ(M, U(R)) i
    letI := laurentModuleAt R M i
    letI := isScalarTower_chartPolynomialModule_laurentModuleAt R M i
    ProjectiveLattice (Polynomial R) R[T;T⁻¹] Γ(M, U(R)) := by
  let K := PolynomialLattices.ofBundle hM (LinearEquiv.refl R[T;T⁻¹] Γ(M, U(R)))
  let := chartPolynomialModule R Γ(M, U(R)) i
  let P := K.chart i
  have hp := K.localized i
  have hfg := K.finite i
  have hproj := K.projective i
  let := laurentModuleAt R M i
  have := isScalarTower_chartPolynomialModule_laurentModuleAt R M i
  have hi := IsLocalizedModule.isBaseChange (Submonoid.powers Polynomial.X) R[T;T⁻¹]
    P.subtype
  exact
    { toSubmodule := P
      fg := Module.Finite.iff_fg.mp hfg
      projective := hproj
      span_eq_top := by
        simpa only [← LinearMap.coe_range, Submodule.range_subtype] using hi.span_range_eq_top }

@[simp] theorem coe_chartPolynomialLattice :
    (chartPolynomialLattice hM i : Set Γ(M, U(R))) = chartRange R M i := by
  change ((PolynomialLattices.ofBundle hM (LinearEquiv.refl R[T;T⁻¹] Γ(M, U(R)))).chart i :
    Set Γ(M, U(R))) = chartRange R M i
  rw [PolynomialLattices.coe_ofBundle_chart]
  exact Set.image_id _

private theorem toSubmodule_powerSeries_chartPolynomialLattice :
    letI := chartPolynomialModule R Γ(M, U(R)) i
    letI := laurentModuleAt R M i
    letI := isScalarTower_chartPolynomialModule_laurentModuleAt R M i
    ((chartPolynomialLattice hM i).powerSeries (isBaseChange_torusExpansion R M i)).toSubmodule =
      formalChart R M i := by
  let := chartPolynomialModule R Γ(M, U(R)) i
  let := laurentModuleAt R M i
  have := isScalarTower_chartPolynomialModule_laurentModuleAt R M i
  rw [ProjectiveLattice.toSubmodule_powerSeries, formalChart_eq_span]
  change Submodule.span R⟦X⟧ (torusExpansion R M i ''
    (chartPolynomialLattice hM i : Set Γ(M, U(R)))) = _
  rw [coe_chartPolynomialLattice]

/-- At each end, the power series span of regular sections of a vector
bundle is finite projective and spans the whole punctured expansion. -/
@[expose] def formalChartLattice : ProjectiveLattice R⟦X⟧ R⸨X⸩ (torusExpansionModule R M i) :=
  { toSubmodule := formalChart R M i
    fg := by
      let := chartPolynomialModule R Γ(M, U(R)) i
      let := laurentModuleAt R M i
      have := isScalarTower_chartPolynomialModule_laurentModuleAt R M i
      rw [← toSubmodule_powerSeries_chartPolynomialLattice hM i]
      exact ((chartPolynomialLattice hM i).powerSeries (isBaseChange_torusExpansion R M i)).fg
    projective := by
      let := chartPolynomialModule R Γ(M, U(R)) i
      let := laurentModuleAt R M i
      have := isScalarTower_chartPolynomialModule_laurentModuleAt R M i
      rw [← toSubmodule_powerSeries_chartPolynomialLattice hM i]
      exact ((chartPolynomialLattice hM i).powerSeries
        (isBaseChange_torusExpansion R M i)).projective
    span_eq_top := by
      have := hM.2
      exact span_formalChart R M i }

@[simp] theorem toSubmodule_formalChartLattice :
    (formalChartLattice hM i).toSubmodule = formalChart R M i := by rfl

@[simp] theorem mem_formalChartLattice (x : torusExpansionModule R M i) :
    x ∈ formalChartLattice hM i ↔ x ∈ formalChart R M i := by rfl

end TauCeti.AlgebraicGeometry.projectiveLine
