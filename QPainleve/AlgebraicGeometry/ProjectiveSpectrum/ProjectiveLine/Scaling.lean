/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Base change of projective-line coordinates

Unit scaling in a homogeneous coordinate commutes with changing the coefficient
ring. This lets one compare projective bundle transitions written in different
coordinates on the base.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- Base change takes a projective scaling to scaling by the image of its unit. -/
@[reassoc]
theorem baseChangeProjection_comp_scalingBy (v : Aˣ) :
    baseChangeProjection A B ≫ (scalingBy A v).hom =
      (scalingBy B (v.map (algebraMap A B))).hom ≫ baseChangeProjection A B := by
  have : IsSeparated (terminal.from (projectiveLine A)) := by
    rw [← terminal.comp_from (projectiveLine A ↘ Spec (.of A))]
    infer_instance
  refine TauCeti.ext_of_isSchemeTheoreticallyDominant (polynomialChartι B 1)
    (terminal.from _) (terminal.hom_ext _ _) ?_
  rw [← polynomialPoint_X]
  simp only [← Category.assoc, polynomialPoint_comp_baseChangeProjection,
    polynomialPoint_comp_scalingBy, Units.coe_map, RingHom.comp_apply,
    MonoidHom.coe_ofClass]

/-- The shift acts over the coefficient scheme. -/
instance (q : Aˣ) : (qShift A q).hom.IsOver (Spec (.of A)) :=
  ⟨qShift_hom_over A q⟩

/-- The projective-line shift is equivariant for change of coefficients. -/
@[reassoc]
theorem baseChangeProjection_comp_qShift (q : Aˣ) :
    baseChangeProjection A B ≫ (qShift A q).hom =
      (qShift B (q.map (algebraMap A B))).hom ≫ baseChangeProjection A B := by
  rw [qShift_def, qShift_def, baseChangeProjection_comp_scalingBy, map_inv]

variable (C : Type u) [CommRing C] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

/-- In a tower of coefficient rings the projective-line base-change projections compose. -/
@[reassoc]
theorem baseChangeProjection_comp :
    baseChangeProjection B C ≫ baseChangeProjection A B = baseChangeProjection A C := by
  have : IsSeparated (terminal.from (projectiveLine A)) := by
    rw [← terminal.comp_from (projectiveLine A ↘ Spec (.of A))]
    infer_instance
  refine TauCeti.ext_of_isSchemeTheoreticallyDominant (polynomialChartι C 1)
    (terminal.from _) (terminal.hom_ext _ _) ?_
  rw [← polynomialPoint_X]
  simp only [← Category.assoc, polynomialPoint_comp_baseChangeProjection,
    RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq A B C]

variable (R : Type u) [CommRing R] (q : Rˣ)

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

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

end TauCeti.AlgebraicGeometry.projectiveLine
