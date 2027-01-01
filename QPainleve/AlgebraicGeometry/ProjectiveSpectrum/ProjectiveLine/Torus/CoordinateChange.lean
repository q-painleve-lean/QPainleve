/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Inversion
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Coordinates
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic

/-! # Change of base, inversion and scaling on Laurent sections -/

public noncomputable section

open AlgebraicGeometry CategoryTheory LaurentPolynomial

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

section Shift

variable (q : Rˣ)

private theorem le_qShift_preimage (i : Fin 2) :
    D(i) ≤ (qShift R q).hom ⁻¹ᵁ D(i) := by
  have h : (polynomialChartι R i ≫ (qShift R q).hom) ⁻¹ᵁ D(i) = ⊤ := by
    rw [← polynomialPoint_X]
    fin_cases i
    · erw [polynomialPoint_chartZero_comp_qShift, preimage_polynomialPoint_basicOpen_self]
    · erw [polynomialPoint_chartOne_comp_qShift, preimage_polynomialPoint_basicOpen_self]
  rw [Scheme.Hom.comp_preimage] at h
  conv_lhs => rw [← opensRange_polynomialChartι, ← Scheme.Hom.image_top_eq_opensRange, ← h]
  exact Scheme.Hom.image_preimage_le _ _

/-- Each polynomial chart is invariant under the shift. -/
@[simp] theorem qShift_preimage_basicOpen_coord (i : Fin 2) :
    (qShift R q).hom ⁻¹ᵁ D(i) = D(i) := by
  refine le_antisymm ?_ (le_qShift_preimage R q i)
  have h : D(i) ≤ (qShift R q).inv ⁻¹ᵁ D(i) := by
    change D(i) ≤ (qShift R q).symm.hom ⁻¹ᵁ D(i)
    rw [qShift_symm]
    exact le_qShift_preimage R q⁻¹ i
  exact ((qShift R q).hom.preimage_mono h).trans (by
    rw [← Scheme.Hom.comp_preimage, Iso.hom_inv_id]
    exact le_rfl)

/-- The shift preserves the common torus. -/
theorem qShift_preimage_inf_basicOpen_coord : (qShift R q).hom ⁻¹ᵁ U = U := by
  rw [Scheme.Hom.preimage_inf, qShift_preimage_basicOpen_coord, qShift_preimage_basicOpen_coord]

local notation "hσ" => Eq.ge (qShift_preimage_inf_basicOpen_coord R q)

/-- The pullback acts by Laurent rescaling in the coordinate at zero. -/
theorem qShift_appLE_torusCoordinateAlgEquiv_zero (p : R[T;T⁻¹]) :
    (qShift R q).hom.appLE U U hσ (torusCoordinateAlgEquiv R 0 p) =
      torusCoordinateAlgEquiv R 0 (rescale R q p) :=
  appLE_torusCoordinateAlgEquiv R 0 0 (qShift R q).hom
    (rescale R q).toRingHom (torusChart_zero_comp_qShift R q) hσ p

/-- At infinity the multiplier is inverted. -/
theorem qShift_appLE_torusCoordinateAlgEquiv_one (p : R[T;T⁻¹]) :
    (qShift R q).hom.appLE U U hσ (torusCoordinateAlgEquiv R 1 p) =
      torusCoordinateAlgEquiv R 1 (rescale R q⁻¹ p) :=
  appLE_torusCoordinateAlgEquiv R 1 1 (qShift R q).hom
    (rescale R q⁻¹).toRingHom (torusChart_one_comp_qShift R q) hσ p

end Shift

/-- Swapping the ends preserves their common torus. -/
theorem coordinateSwap_preimage_inf_basicOpen_coord :
    (coordinateSwap R).hom ⁻¹ᵁ U = U := by
  have hi : (coordinateSwap R).inv = (coordinateSwap R).hom :=
    congrArg Iso.hom (coordinateSwap_symm R)
  have ht : torusChart R 0 ≫ (coordinateSwap R).hom = torusChart R 1 := by
    rw [torusChart_eq_polynomialPoint, polynomialPoint_comp_coordinateSwap]
    exact (torusChart_eq_polynomialPoint R 1).symm
  rw [← Scheme.Hom.inv_image]
  simp only [hi]
  rw [← image_torusChart_top R 0, ← Scheme.Hom.comp_image]
  simp only [ht, image_torusChart_top]

/-- Pullback by the exchange of homogeneous coordinates is Laurent inversion. -/
theorem coordinateSwap_appLE_torusCoordinateAlgEquiv (p : R[T;T⁻¹]) :
    (coordinateSwap R).hom.appLE U U (coordinateSwap_preimage_inf_basicOpen_coord R).ge
        (torusCoordinateAlgEquiv R 0 p) =
      torusCoordinateAlgEquiv R 0 (invert p) := by
  rw [← torusCoordinateAlgEquiv_one]
  refine appLE_torusCoordinateAlgEquiv R 0 1 (coordinateSwap R).hom (RingHom.id _)
    ?_ (coordinateSwap_preimage_inf_basicOpen_coord R).ge p
  rw [show CommRingCat.ofHom (RingHom.id R[T;T⁻¹]) = 𝟙 _ from rfl, Spec.map_id, Category.id_comp]
  rw [torusChart_eq_polynomialPoint, polynomialPoint_comp_coordinateSwap]
  exact (torusChart_eq_polynomialPoint R 0).symm

variable (S : Type u) [CommRing S] [Algebra R S] (i : Fin 2)
local notation "ℬ" => TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)
local notation "V" => Proj.basicOpen ℬ (coord S 0) ⊓ Proj.basicOpen ℬ (coord S 1)

/-- The Laurent chart map commutes with extension of the coefficient ring. -/
@[reassoc]
theorem torusChart_comp_baseChangeProjection :
    torusChart S i ≫ baseChangeProjection R S =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S))) ≫
        torusChart R i := by
  rw [torusChart_eq_polynomialPoint, polynomialPoint_comp_baseChangeProjection,
    torusChart_eq_polynomialPoint, SpecMap_polynomialPoint, mapRingHom_T]
  congr 1
  ext
  simp

/-- Pullback under arbitrary base change acts coefficientwise on both Laurent charts. -/
theorem baseChangeProjection_appLE_torusCoordinateAlgEquiv (p : R[T;T⁻¹]) :
    (baseChangeProjection R S).appLE U V (by
      rw [Scheme.Hom.preimage_inf, baseChangeProjection_preimage_basicOpen_coord,
        baseChangeProjection_preimage_basicOpen_coord]) (torusCoordinateAlgEquiv R i p) =
      torusCoordinateAlgEquiv S i (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S) p) :=
  appLE_torusCoordinateAlgEquiv R i i _ _ (torusChart_comp_baseChangeProjection R S i)
    (by rw [Scheme.Hom.preimage_inf, baseChangeProjection_preimage_basicOpen_coord,
      baseChangeProjection_preimage_basicOpen_coord]) p

end TauCeti.AlgebraicGeometry.projectiveLine
