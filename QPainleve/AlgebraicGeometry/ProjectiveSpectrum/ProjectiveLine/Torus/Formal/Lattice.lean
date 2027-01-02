/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Recovery
import QPainleve.RingTheory.LaurentSeries.Polynomial.Projective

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
