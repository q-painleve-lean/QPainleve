/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Inversion
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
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
