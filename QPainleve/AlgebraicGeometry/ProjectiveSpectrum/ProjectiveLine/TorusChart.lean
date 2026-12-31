/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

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
    torusChart R i = Spec.map (CommRingCat.ofHom Polynomial.toLaurent) ≫ polynomialChartι R i := by
  rw [torusChart_eq_polynomialPoint, polynomialPoint_def]
  congr 2
  ext <;> simp [← LaurentPolynomial.C_eq_algebraMap]

@[reassoc (attr := simp)]
theorem torusChart_over :
    torusChart R i ≫ (projectiveLine R ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])) := by
  rw [torusChart_eq_polynomialPoint, polynomialPoint_over]

local instance :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := R)))) :=
  IsOpenImmersion.of_isLocalization Polynomial.X

instance : IsOpenImmersion (torusChart R i) := by
  rw [torusChart_eq_comp]
  infer_instance

/-- Both parametrizations cover exactly the overlap. -/
theorem opensRange_torusChart :
    (torusChart R i).opensRange =
      (polynomialChartι R i).opensRange ⊓ (polynomialChartι R i.rev).opensRange := by
  have h : (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := R)))).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial R) := by
    exact TopologicalSpace.Opens.ext
      (PrimeSpectrum.localization_away_comap_range R[T;T⁻¹] Polynomial.X)
  simp only [torusChart_eq_comp, Scheme.Hom.opensRange_comp, h,
    ← polynomialChartι_preimage_basicOpen_rev R i, Scheme.Hom.image_preimage_eq_opensRange_inf,
    opensRange_polynomialChartι R i.rev]

instance [Nontrivial R] : Nonempty ((torusChart R i) ''ᵁ ⊤) := by
  obtain ⟨p⟩ : Nonempty (Spec (.of R[T;T⁻¹])) := inferInstance
  exact ⟨⟨torusChart R i p, p, trivial, rfl⟩⟩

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

end TauCeti.AlgebraicGeometry.projectiveLine
