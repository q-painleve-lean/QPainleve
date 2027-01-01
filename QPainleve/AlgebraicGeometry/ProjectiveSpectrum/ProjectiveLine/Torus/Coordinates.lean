/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.Algebra.Polynomial.Laurent.Action
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Extension
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TorusChart
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Transition

/-! # Laurent coordinates and both polynomial inclusions on the projective line -/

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

variable (i : Fin 2)

/-- Laurent coordinates on the common open, with parameter the coordinate of chart `i`. -/
def torusCoordinateAlgEquiv : R[T;T⁻¹] ≃ₐ[R] Γ(P, U) :=
  (torusChart R i).chartAlgEquivOfEq (torusChart_over R i) (image_torusChart_top R i)

/-- Restricting from either affine chart is the ordinary polynomial inclusion
in the corresponding Laurent coordinate. -/
theorem restrict_affineCoordinateAlgEquiv (p : Polynomial R) :
    (P).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op
        (affineCoordinateAlgEquiv R i p) =
      torusCoordinateAlgEquiv R i (Polynomial.toLaurent p) := by
  rw [← Scheme.Hom.id_appLE, ← chartAlgEquivOfEq_polynomialChartι]
  exact (torusChart R i).appLE_chartAlgEquivOfEq (torusChart_over R i)
    (image_torusChart_top R i) (polynomialChartι R i) (polynomialChartι_over R i) (V := D(i))
    (by rw [Scheme.Hom.image_top_eq_opensRange, opensRange_polynomialChartι])
    (𝟙 P) (algebraMap (Polynomial R) R[T;T⁻¹])
    ((Category.comp_id _).trans (torusChart_eq_comp R i)) (inf_basicOpen_coord_le R i) p

@[simp] theorem torusCoordinateAlgEquiv_T_one :
    torusCoordinateAlgEquiv R i (T 1) =
      (P).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op (affineCoordinate R i) := by
  rw [← Polynomial.toLaurent_X, ← restrict_affineCoordinateAlgEquiv, affineCoordinateAlgEquiv_X]

/-- The transition unit for twists, in the coordinate of the first chart. -/
theorem torusCoordinateAlgEquiv_zero_T (n : ℤ) :
    torusCoordinateAlgEquiv R 0 (T n) =
      ↑(affineCoordinateUnit R (V := U) inf_le_left inf_le_right ^ n) := by
  let e := torusCoordinateAlgEquiv R 0
  have he : Units.map e.toAlgHom.toMonoidHom (genericUnit R) =
      affineCoordinateUnit R (V := U) inf_le_left inf_le_right := by
    apply Units.ext
    change e ↑(genericUnit R) = _
    rw [genericUnit_val, coe_affineCoordinateUnit]
    exact torusCoordinateAlgEquiv_T_one R 0
  rw [← he, ← map_zpow, ← genericUnit_zpow_val]
  rfl

/-- Changing the choice of chart inverts the Laurent parameter. -/
theorem torusCoordinateAlgEquiv_one (p : R[T;T⁻¹]) :
    torusCoordinateAlgEquiv R 1 p = torusCoordinateAlgEquiv R 0 (invert p) := by
  suffices torusCoordinateAlgEquiv R 1 = invert.trans (torusCoordinateAlgEquiv R 0) by
    rw [this]
    rfl
  apply AlgEquiv.coe_toAlgHom_injective
  apply LaurentPolynomial.algHom_ext
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, invert_T,
    torusCoordinateAlgEquiv_zero_T, zpow_neg_one, torusCoordinateAlgEquiv_T_one,
    coe_affineCoordinateUnit_inv]

/-- Express restriction of either polynomial chart in the fixed coordinate at zero. -/
theorem torusCoordinateAlgEquiv_zero_symm_restrict_affineCoordinateAlgEquiv (p : Polynomial R) :
    (torusCoordinateAlgEquiv R 0).symm
      ((P).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op
        (affineCoordinateAlgEquiv R i p)) =
      Polynomial.aeval (T (if i = 0 then 1 else -1) : R[T;T⁻¹]) p := by
  rw [restrict_affineCoordinateAlgEquiv]
  fin_cases i
  · simp
  · erw [torusCoordinateAlgEquiv_one, AlgEquiv.symm_apply_apply, invert_toLaurent]
    rfl

/-- Transition functions have opposite exponents in the second coordinate. -/
theorem torusCoordinateAlgEquiv_one_T (n : ℤ) :
    torusCoordinateAlgEquiv R 1 (T n) =
      ↑(affineCoordinateUnit R (V := U) inf_le_left inf_le_right ^ (-n)) := by
  rw [torusCoordinateAlgEquiv_one, invert_T, torusCoordinateAlgEquiv_zero_T]

/-- A square with an explicit map on Laurent rings computes pullback on the overlap. -/
theorem appLE_torusCoordinateAlgEquiv {S : Type u} [CommRing S] (j : Fin 2)
    (f : projectiveLine S ⟶ P) (φ : R[T;T⁻¹] →+* S[T;T⁻¹])
    (h : torusChart S j ≫ f = Spec.map (CommRingCat.ofHom φ) ≫ torusChart R i)
    (hle : Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S))
      (coord S 0) ⊓ Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S))
      (coord S 1) ≤ f ⁻¹ᵁ U) (p : R[T;T⁻¹]) :
    f.appLE U _ hle (torusCoordinateAlgEquiv R i p) =
      torusCoordinateAlgEquiv S j (φ p) :=
  (torusChart S j).appLE_chartAlgEquivOfEq (torusChart_over S j)
    (image_torusChart_top S j) _ (torusChart_over R i) (image_torusChart_top R i)
    f φ h hle p

end TauCeti.AlgebraicGeometry.projectiveLine
