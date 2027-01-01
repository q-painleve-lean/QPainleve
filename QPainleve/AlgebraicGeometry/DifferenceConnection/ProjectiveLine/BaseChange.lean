/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Comparison
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
import TauCeti.Algebra.Algebra.Hom

/-! # Base change of difference connections for a projective-line shift -/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {R : Type u} [CommRing R] {I : (projectiveLine R).IdealSheafData}
    (q : Rˣ) (E F : RelativeDifferenceConnection (qShift R q).hom I)
    (A T : Type u) [CommRing A] [Algebra R A] [CommRing T] [Algebra A T] [Algebra R T]
    [IsScalarTower R A T]

local notation "qA" => Units.map (algebraMap R A : R →* A) q
local notation "IA" => Scheme.IdealSheafData.comap I (baseChangeProjection R A)

/-- Equivariant pullback along the change of coefficients of the projective line,
with the shift and the pole ideal transported together. -/
def qShiftPullback (I : (projectiveLine R).IdealSheafData) :
    RelativeDifferenceConnection (qShift R q).hom I ⥤
      RelativeDifferenceConnection (qShift A qA).hom (I.comap (baseChangeProjection R A)) :=
  pullback (baseChangeProjection R A) (baseChangeProjection_comp_qShift R A q) I

local notation "D(" S ")" => qShiftPullback q S I

/-- Express coefficient extension as equivariant pullback along the projection. -/
theorem qShiftPullback_def :
    D(A) = pullback (baseChangeProjection R A) (baseChangeProjection_comp_qShift R A q) I :=
  (rfl)

/-- The underlying bundle is the ordinary pullback. -/
@[simp] theorem qShiftPullback_obj_sheaf :
    (D(A).obj E).sheaf = (FiniteLocallyFreeSheaf.pullback (baseChangeProjection R A)).obj E.sheaf :=
  pullback_obj_sheaf ..

/-- Coefficient extension acts on the underlying bundle map by pullback. -/
@[simp] theorem qShiftPullback_map_hom {E F : RelativeDifferenceConnection (qShift R q).hom I}
    (f : E ⟶ F) :
    (D(A).map f).hom.hom =
      eqToHom (qShiftPullback_obj_sheaf q E A) ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeProjection R A)).map f.hom.hom ≫
        eqToHom (qShiftPullback_obj_sheaf q F A).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact pullback_map_hom ..

/-- The isomorphism test at the original coefficient ring detects exactly
isomorphisms of the original connections. -/
@[simp] theorem nonempty_iso_qShiftPullback_self_iff :
    Nonempty (D(R).obj E ≅ D(R).obj F) ↔ Nonempty (E ≅ F) := by
  have : IsIso (baseChangeProjection R R) := by rw [baseChangeProjection_self]; infer_instance
  exact nonempty_iso_pullback_iff_of_isIso (baseChangeProjection R R)
    (baseChangeProjection_comp_qShift R R q) E F

/-- Testing for an isomorphism after scalar extension is unchanged by
an intermediate extension. This also applies over nonreduced algebras. -/
@[simp] theorem nonempty_iso_qShiftPullback_qShiftPullback_iff :
    Nonempty ((qShiftPullback qA T IA).obj (D(A).obj E) ≅
      (qShiftPullback qA T IA).obj (D(A).obj F)) ↔ Nonempty (D(T).obj E ≅ D(T).obj F) := by
  simp only [qShiftPullback_def]
  exact nonempty_iso_pullback_pullback_iff _ _ (baseChangeProjection_comp_qShift R A q)
    (baseChangeProjection_comp_qShift A T qA)
    (congrArg (fun u ↦ (qShift T u).hom)
      (AlgHom.units_map_units_map_algebraMap (IsScalarTower.toAlgHom R A T) q))
    (baseChangeProjection_comp_qShift R T q) (baseChangeProjection_comp R A T) E F

/-- An isomorphism after one extension gives one after every further extension. -/
theorem nonempty_iso_qShiftPullback_of_tower
    (h : Nonempty (D(A).obj E ≅ D(A).obj F)) : Nonempty (D(T).obj E ≅ D(T).obj F) :=
  (nonempty_iso_qShiftPullback_qShiftPullback_iff q E F A T).mp
    (h.map (qShiftPullback qA T IA).mapIso)

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
