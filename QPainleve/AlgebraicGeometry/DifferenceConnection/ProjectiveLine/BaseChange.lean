/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Comparison
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.BaseChange
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
import TauCeti.Algebra.Algebra.Hom
import TauCeti.CategoryTheory.Functor.Basic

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

local notation "qT" => Units.map (algebraMap R T : R →* T) q
local notation "qAT" => Units.map (algebraMap A T : A →* T) qA

/-- Identify the target of extension along the identity with the original category,
transporting both the shift and the pole complement. -/
def qShiftPullbackIdEquiv (I : (projectiveLine R).IdealSheafData) :
    RelativeDifferenceConnection (qShift R (q.map (algebraMap R R))).hom
      (I.comap (baseChangeProjection R R)) ≌ RelativeDifferenceConnection (qShift R q).hom I :=
  equivOfEqOfComplEq (by simp) (by rw [baseChangeProjection_self, Scheme.IdealSheafData.comap_id])

/-- Extension along the identity compares naturally with the original connection,
including its horizontal morphisms. -/
def qShiftPullbackId (I : (projectiveLine R).IdealSheafData) :
    qShiftPullback q R I ⋙ (qShiftPullbackIdEquiv q I).functor ≅ 𝟭 _ := by
  rw [qShiftPullback_def]
  exact pullbackIdOfEq _ (baseChangeProjection_comp_qShift R R q) (by simp)
    (baseChangeProjection_self R) I

/-- Identify the two target categories for a tower of coefficient extensions. -/
def qShiftPullbackCompEquiv (I : (projectiveLine R).IdealSheafData) :
    RelativeDifferenceConnection (qShift T qAT).hom (Scheme.IdealSheafData.comap
      (I.comap (baseChangeProjection R A)) (baseChangeProjection A T)) ≌
      RelativeDifferenceConnection (qShift T qT).hom (I.comap (baseChangeProjection R T)) :=
  equivOfEqOfComplEq (congrArg (fun u ↦ (qShift T u).hom)
    (AlgHom.units_map_units_map_algebraMap (IsScalarTower.toAlgHom R A T) q))
    (by rw [← Scheme.IdealSheafData.comap_comp, baseChangeProjection_comp_baseChangeProjection])

/-- A horizontal map pulled back through an intermediate algebra agrees naturally
with its direct pullback after identifying the shifts and the poles. -/
def qShiftPullbackComp (I : (projectiveLine R).IdealSheafData) :
    qShiftPullback q A I ⋙ qShiftPullback qA T (I.comap (baseChangeProjection R A)) ⋙
      (qShiftPullbackCompEquiv q A T I).functor ≅ qShiftPullback q T I := by
  simp only [qShiftPullback_def]
  exact pullbackCompOfEq _ _ (baseChangeProjection_comp_qShift R A q)
    (baseChangeProjection_comp_qShift A T qA)
    (congrArg (fun u ↦ (qShift T u).hom)
      (AlgHom.units_map_units_map_algebraMap (IsScalarTower.toAlgHom R A T) q))
    (baseChangeProjection_comp_qShift R T q) (baseChangeProjection_comp_baseChangeProjection R A T)
    I

/-- The comparison of the two presentations of the target does not change the bundle. -/
@[simp] theorem qShiftPullbackCompEquiv_functor_comp_forget :
    (qShiftPullbackCompEquiv q A T I).functor ⋙ forget (qShift T qT).hom _ =
      forget (qShift T qAT).hom _ :=
  equivOfEqOfComplEq_functor_comp_forget _ _

/-- Forgetting the horizontal structure in the tower comparison gives the
corresponding comparison of the two bundle-valued functors. -/
def qShiftPullbackCompForget (I : (projectiveLine R).IdealSheafData) :
    qShiftPullback q A I ⋙ qShiftPullback qA T (I.comap (baseChangeProjection R A)) ⋙
      forget (qShift T qAT).hom _ ≅ qShiftPullback q T I ⋙ forget (qShift T qT).hom _ := by
  refine eqToIso ?_ ≪≫ Functor.isoWhiskerRight (qShiftPullbackComp q A T I)
    (forget (qShift T qT).hom _)
  rw [Functor.assoc, Functor.assoc, qShiftPullbackCompEquiv_functor_comp_forget]

/-- The isomorphism test at the original coefficient ring detects exactly
isomorphisms of the original connections. -/
@[simp] theorem nonempty_iso_qShiftPullback_self_iff :
    Nonempty (D(R).obj E ≅ D(R).obj F) ↔ Nonempty (E ≅ F) := by
  rw [← (qShiftPullbackIdEquiv q I).fullyFaithfulFunctor.nonempty_iso_obj_iff]
  let i := qShiftPullbackId q I
  exact (Iso.isoCongr (i.app E) (i.app F)).nonempty_congr

/-- Testing for an isomorphism after scalar extension is unchanged by
an intermediate extension. This also applies over nonreduced algebras. -/
@[simp] theorem nonempty_iso_qShiftPullback_qShiftPullback_iff :
    Nonempty ((qShiftPullback qA T IA).obj (D(A).obj E) ≅
      (qShiftPullback qA T IA).obj (D(A).obj F)) ↔ Nonempty (D(T).obj E ≅ D(T).obj F) := by
  rw [← (qShiftPullbackCompEquiv q A T I).fullyFaithfulFunctor.nonempty_iso_obj_iff]
  let i := qShiftPullbackComp q A T I
  exact (Iso.isoCongr (i.app E) (i.app F)).nonempty_congr

/-- An isomorphism after one extension gives one after every further extension. -/
theorem nonempty_iso_qShiftPullback_of_tower
    (h : Nonempty (D(A).obj E ≅ D(A).obj F)) : Nonempty (D(T).obj E ≅ D(T).obj F) :=
  (nonempty_iso_qShiftPullback_qShiftPullback_iff q E F A T).mp
    (h.map (qShiftPullback qA T IA).mapIso)

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
