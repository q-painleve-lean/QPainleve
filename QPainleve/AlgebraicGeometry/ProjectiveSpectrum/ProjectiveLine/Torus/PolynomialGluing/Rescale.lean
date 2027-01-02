/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-! # Rescaling in the two polynomial chart coordinates -/

public noncomputable section

open scoped Polynomial
open LaurentPolynomial

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R[T;T⁻¹] M]
    [AddCommMonoid N] [Module R[T;T⁻¹] N] (q : Rˣ) (j : Fin 2)

local notation "ε" => ite (j = 0) (1 : ℤ) (-1)
local notation "r" => ite (j = 0) q q⁻¹
local notation "t" => (T ε : R[T;T⁻¹])
local notation "z" => Polynomial.C (Units.val r) * Polynomial.X

/-- Substitution in a chart parameter commutes with the Laurent
rescaling, with the inverse multiplier at infinity. -/
theorem rescale_aeval_chart (p : R[X]) :
    rescale R q (Polynomial.aeval t p) = Polynomial.aeval t (Polynomial.aeval z p) := by
  have he : (rescale R q).comp (Polynomial.aeval t) =
      (Polynomial.aeval t).comp (Polynomial.aeval (R := R) z) := by
    ext
    rw [AlgHom.comp_apply, Polynomial.aeval_X, AlgHom.comp_apply, Polynomial.aeval_X,
      map_mul, Polynomial.aeval_C, Polynomial.aeval_X, rescale_T]
    rw [show q ^ ε = r by split <;> simp]
    rfl
  exact DFunLike.congr_fun he p

private theorem chartTower :
    letI := chartPolynomialModule R M j
    letI := (Polynomial.aeval (R := R) t).toRingHom.toAlgebra
    IsScalarTower R[X] R[T;T⁻¹] M := by
  let := chartPolynomialModule R M j
  let := (Polynomial.aeval (R := R) t).toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_smul fun a x ↦ (chartPolynomialModule_smul R M j a x).symm

variable (f : M →ₛₗ[(rescaleEquiv q).toRingEquiv.toRingHom] N)

/-- View a semilinear map on Laurent modules as a semilinear map over
the chart polynomial ring. -/
def chartPolynomialRescaleMap :
    letI := chartPolynomialModule R M j
    letI := chartPolynomialModule R N j
    M →ₛₗ[(Polynomial.aeval (R := R) z).toRingHom] N :=
  letI := chartPolynomialModule R M j
  letI := chartPolynomialModule R N j
  letI := (Polynomial.aeval (R := R) t).toRingHom.toAlgebra
  letI := chartTower (R := R) (M := M) j
  letI := chartTower (R := R) (M := N) j
  f.restrictScalarsₛₗ (τ := (Polynomial.aeval (R := R) z).toRingHom) (fun p ↦ by
    change rescaleEquiv q (Polynomial.aeval t p) = Polynomial.aeval t (Polynomial.aeval z p)
    rw [rescaleEquiv_apply, rescale_aeval_chart])

@[simp↓] theorem chartPolynomialRescaleMap_apply (x : M) :
    letI := chartPolynomialModule R M j
    letI := chartPolynomialModule R N j
    chartPolynomialRescaleMap q j f x = f x := by
  let := chartPolynomialModule R M j
  let := chartPolynomialModule R N j
  let := (Polynomial.aeval (R := R) t).toRingHom.toAlgebra
  have := chartTower (R := R) (M := M) j
  have := chartTower (R := R) (M := N) j
  rw [chartPolynomialRescaleMap, LinearMap.restrictScalarsₛₗ_apply]

end TauCeti.AlgebraicGeometry.projectiveLine
