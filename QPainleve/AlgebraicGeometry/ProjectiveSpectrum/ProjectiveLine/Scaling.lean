/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Coordinate.Map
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

variable (R : Type u) [CommRing R] (q : Rˣ)

/-- The projective scaling is the projectivization of the diagonal map. -/
theorem scalingBy_hom_eq_symmetricAlgebraMapIso_hom (t : Rˣ) :
    (scalingBy R t).hom = (Proj.symmetricAlgebraMapIso R (diagonal R t)).hom := by
  apply TauCeti.ext_of_isSchemeTheoreticallyDominant (torusInclusion R)
    (projectiveLine R ↘ Spec (.of R))
  · rw [scalingBy_hom_over, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      Proj.symmetricAlgebraMapIso_hom_projToSpec]
  · rw [torusInclusion_eq_polynomialPoint, polynomialPoint_comp_scalingBy,
      Proj.symmetricAlgebraMapIso_hom, polynomialPoint_eq_fromGlobalSections,
      polynomialPoint_eq_fromGlobalSections, Proj.fromOfGlobalSections_map]
    simp only [RingHom.comp_assoc, pointCoordinates_comp_diagonal]

/-- The shift acts over the coefficient scheme. -/
instance : (qShift R q).hom.IsOver (Spec (.of R)) :=
  ⟨qShift_hom_over R q⟩

/-- The projective-line shift is equivariant for change of coefficients. -/
@[reassoc]
theorem baseChangeProjection_comp_qShift (q : Aˣ) :
    baseChangeProjection A B ≫ (qShift A q).hom =
      (qShift B (q.map (algebraMap A B))).hom ≫ baseChangeProjection A B := by
  rw [qShift_def, qShift_def, baseChangeProjection_comp_scalingBy, map_inv]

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
