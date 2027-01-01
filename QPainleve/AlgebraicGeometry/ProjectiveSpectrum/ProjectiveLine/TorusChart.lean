/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.OpenImmersion.LaurentPolynomial
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.Algebra.Polynomial.Laurent.Basic

/-! # The two Laurent coordinates on the overlap of the projective line -/

public noncomputable section

open AlgebraicGeometry CategoryTheory LaurentPolynomial

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R] (i : Fin 2)

/-- The overlap parametrized by the affine coordinate of chart `i`. In chart zero
the coordinate is multiplied by `q` under `qShift`, in chart one by `q⁻¹`. -/
def torusChart : Spec (.of R[T;T⁻¹]) ⟶ projectiveLine R :=
  polynomialPoint R (algebraMap R R[T;T⁻¹]) i (T 1)

/-- The Laurent parameter gives the polynomial point of chart `i` at `T 1`. -/
theorem torusChart_eq_polynomialPoint :
    torusChart R i = polynomialPoint R (algebraMap R R[T;T⁻¹]) i (T 1) := by
  rw [torusChart]

theorem torusChart_eq_comp :
    torusChart R i =
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial R) R[T;T⁻¹])) ≫ polynomialChartι R i := by
  rw [torusChart_eq_polynomialPoint, polynomialPoint_def]
  congr 2
  ext <;> simp [← LaurentPolynomial.C_eq_algebraMap]

@[reassoc (attr := simp)]
theorem torusChart_over :
    torusChart R i ≫ (projectiveLine R ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])) := by
  rw [torusChart_eq_polynomialPoint, polynomialPoint_over]

instance : IsOpenImmersion (torusChart R i) := by
  rw [torusChart_eq_comp]
  infer_instance

/-- Both parametrizations cover exactly the overlap. -/
theorem opensRange_torusChart :
    (torusChart R i).opensRange =
      (polynomialChartι R i).opensRange ⊓ (polynomialChartι R i.rev).opensRange := by
  have h : (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial R) R[T;T⁻¹]))).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial R) := by
    exact TopologicalSpace.Opens.ext
      (PrimeSpectrum.localization_away_comap_range R[T;T⁻¹] Polynomial.X)
  simp only [torusChart_eq_comp, Scheme.Hom.opensRange_comp, h,
    ← polynomialChartι_preimage_basicOpen_rev R i, Scheme.Hom.image_preimage_eq_opensRange_inf,
    opensRange_polynomialChartι R i.rev]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

/-- Both choices of the parameter give the same open in the order zero, infinity. -/
theorem image_torusChart_top : torusChart R i ''ᵁ ⊤ = U := by
  rw [Scheme.Hom.image_top_eq_opensRange, opensRange_torusChart,
    opensRange_polynomialChartι, opensRange_polynomialChartι]
  fin_cases i
  · rfl
  · exact inf_comm _ _

@[reassoc]
theorem torusChart_zero_comp_qShift (q : Rˣ) :
    torusChart R 0 ≫ (qShift R q).hom =
      Spec.map (CommRingCat.ofHom (rescale R q).toRingHom) ≫ torusChart R 0 := by
  erw [torusChart_eq_polynomialPoint, polynomialPoint_chartZero_comp_qShift,
    SpecMap_polynomialPoint, (rescale R q).comp_algebraMap]
  simp [← C_eq_algebraMap]

@[reassoc]
theorem torusChart_one_comp_qShift (q : Rˣ) :
    torusChart R 1 ≫ (qShift R q).hom =
      Spec.map (CommRingCat.ofHom (rescale R q⁻¹).toRingHom) ≫ torusChart R 1 := by
  erw [torusChart_eq_polynomialPoint, polynomialPoint_chartOne_comp_qShift,
    SpecMap_polynomialPoint, (rescale R q⁻¹).comp_algebraMap]
  simp [← C_eq_algebraMap]

/-- The Laurent chart map commutes with extension of the coefficient ring. -/
@[reassoc]
theorem torusChart_comp_baseChangeProjection (S : Type u) [CommRing S] [Algebra R S]
    (i : Fin 2) :
    torusChart S i ≫ baseChangeProjection R S =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S))) ≫
        torusChart R i := by
  rw [torusChart_eq_polynomialPoint, polynomialPoint_comp_baseChangeProjection,
    torusChart_eq_polynomialPoint, SpecMap_polynomialPoint, mapRingHom_T]
  congr 1
  ext
  simp

end TauCeti.AlgebraicGeometry.projectiveLine
