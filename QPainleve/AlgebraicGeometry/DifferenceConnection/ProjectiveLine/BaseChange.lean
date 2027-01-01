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

/-- Re-identifying the identity extension preserves the underlying bundle functor. -/
-- Match the composite before simp normalizes the scalar map in its source category.
@[simp↓] theorem qShiftPullbackIdEquiv_functor_comp_forget :
    (qShiftPullbackIdEquiv q I).functor ⋙ forget (qShift R q).hom I =
      forget (qShift R (q.map (algebraMap R R))).hom (I.comap (baseChangeProjection R R)) :=
  equivOfEqOfComplEq_functor_comp_forget _ _

@[simp] theorem qShiftPullbackIdEquiv_obj_sheaf
    (M : RelativeDifferenceConnection (qShift R (q.map (algebraMap R R))).hom
      (I.comap (baseChangeProjection R R))) :
    ((qShiftPullbackIdEquiv q I).functor.obj M).sheaf = M.sheaf :=
  equivOfEqOfComplEq_obj_sheaf _ _ M

@[simp] theorem qShiftPullbackIdEquiv_map_hom
    {M N : RelativeDifferenceConnection (qShift R (q.map (algebraMap R R))).hom
      (I.comap (baseChangeProjection R R))} (f : M ⟶ N) :
    ((qShiftPullbackIdEquiv q I).functor.map f).hom.hom =
      eqToHom (qShiftPullbackIdEquiv_obj_sheaf q M) ≫ f.hom.hom ≫
        eqToHom (qShiftPullbackIdEquiv_obj_sheaf q N).symm :=
  equivOfEqOfComplEq_map_hom _ _ f

@[simp↓] theorem qShiftPullbackIdEquiv_inverse_comp_forget :
    (qShiftPullbackIdEquiv q I).inverse ⋙
      forget (qShift R (q.map (algebraMap R R))).hom (I.comap (baseChangeProjection R R)) =
      forget (qShift R q).hom I := by
  rw [qShiftPullbackIdEquiv, equivOfEqOfComplEq_inverse, equivOfEqOfComplEq_functor_comp_forget]

@[simp] theorem qShiftPullbackIdEquiv_inverse_obj_sheaf
    (M : RelativeDifferenceConnection (qShift R q).hom I) :
    ((qShiftPullbackIdEquiv q I).inverse.obj M).sheaf = M.sheaf :=
  equivOfEqOfComplEq_inverse_obj_sheaf _ _ M

@[simp] theorem qShiftPullbackIdEquiv_inverse_map_hom
    {M N : RelativeDifferenceConnection (qShift R q).hom I} (f : M ⟶ N) :
    ((qShiftPullbackIdEquiv q I).inverse.map f).hom.hom =
      eqToHom (qShiftPullbackIdEquiv_inverse_obj_sheaf q M) ≫ f.hom.hom ≫
        eqToHom (qShiftPullbackIdEquiv_inverse_obj_sheaf q N).symm :=
  equivOfEqOfComplEq_inverse_map_hom _ _ f

@[simp] theorem qShiftPullbackIdEquiv_unitIso_hom_app_hom_hom
    (M : RelativeDifferenceConnection (qShift R (q.map (algebraMap R R))).hom
      (I.comap (baseChangeProjection R R))) :
    ((qShiftPullbackIdEquiv q I).unitIso.hom.app M).hom.hom =
      eqToHom (by simp only [Functor.id_obj, Functor.comp_obj,
        qShiftPullbackIdEquiv_obj_sheaf, qShiftPullbackIdEquiv_inverse_obj_sheaf]) :=
  equivOfEqOfComplEq_unitIso_hom_app_hom_hom _ _ M

@[simp] theorem qShiftPullbackIdEquiv_unitIso_inv_app_hom_hom
    (M : RelativeDifferenceConnection (qShift R (q.map (algebraMap R R))).hom
      (I.comap (baseChangeProjection R R))) :
    ((qShiftPullbackIdEquiv q I).unitIso.inv.app M).hom.hom =
      eqToHom (by simp only [Functor.id_obj, Functor.comp_obj,
        qShiftPullbackIdEquiv_obj_sheaf, qShiftPullbackIdEquiv_inverse_obj_sheaf]) :=
  equivOfEqOfComplEq_unitIso_inv_app_hom_hom _ _ M

@[simp] theorem qShiftPullbackIdEquiv_counitIso_hom_app_hom_hom
    (M : RelativeDifferenceConnection (qShift R q).hom I) :
    ((qShiftPullbackIdEquiv q I).counitIso.hom.app M).hom.hom =
      eqToHom (by simp only [Functor.id_obj, Functor.comp_obj,
        qShiftPullbackIdEquiv_obj_sheaf, qShiftPullbackIdEquiv_inverse_obj_sheaf]) :=
  equivOfEqOfComplEq_counitIso_hom_app_hom_hom _ _ M

@[simp] theorem qShiftPullbackIdEquiv_counitIso_inv_app_hom_hom
    (M : RelativeDifferenceConnection (qShift R q).hom I) :
    ((qShiftPullbackIdEquiv q I).counitIso.inv.app M).hom.hom =
      eqToHom (by simp only [Functor.id_obj, Functor.comp_obj,
        qShiftPullbackIdEquiv_obj_sheaf, qShiftPullbackIdEquiv_inverse_obj_sheaf]) :=
  equivOfEqOfComplEq_counitIso_inv_app_hom_hom _ _ M

/-- Extension along the identity compares naturally with the original connection,
including its horizontal morphisms. -/
def qShiftPullbackId (I : (projectiveLine R).IdealSheafData) :
    qShiftPullback q R I ⋙ (qShiftPullbackIdEquiv q I).functor ≅ 𝟭 _ := by
  exact pullbackIdOfEq _ (baseChangeProjection_comp_qShift R R q) (by simp)
    (baseChangeProjection_self R) I

@[simp] theorem qShiftPullbackId_hom_app_hom_hom :
    ((qShiftPullbackId q I).hom.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, qShiftPullbackIdEquiv_obj_sheaf,
        qShiftPullback_obj_sheaf, baseChangeProjection_self]) ≫
        (FiniteLocallyFreeSheaf.pullbackId (projectiveLine R)).hom.app E.sheaf :=
  pullbackIdOfEq_hom_app_hom_hom E _ (baseChangeProjection_comp_qShift R R q) (by simp)
    (baseChangeProjection_self R)

@[simp] theorem qShiftPullbackId_inv_app_hom_hom :
    ((qShiftPullbackId q I).inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackId (projectiveLine R)).inv.app E.sheaf ≫
        eqToHom (by simp only [Functor.comp_obj, qShiftPullbackIdEquiv_obj_sheaf,
          qShiftPullback_obj_sheaf, baseChangeProjection_self]) :=
  pullbackIdOfEq_inv_app_hom_hom E _ (baseChangeProjection_comp_qShift R R q) (by simp)
    (baseChangeProjection_self R)

private theorem qShift_hom_tower : (qShift T qAT).hom = (qShift T qT).hom :=
  congrArg (fun u ↦ (qShift T u).hom)
    (AlgHom.units_map_units_map_algebraMap (IsScalarTower.toAlgHom R A T) q)

/-- Identify the two target categories for a tower of coefficient extensions. -/
def qShiftPullbackCompEquiv (I : (projectiveLine R).IdealSheafData) :
    RelativeDifferenceConnection (qShift T qAT).hom (Scheme.IdealSheafData.comap
      (I.comap (baseChangeProjection R A)) (baseChangeProjection A T)) ≌
      RelativeDifferenceConnection (qShift T qT).hom (I.comap (baseChangeProjection R T)) :=
  equivOfEqOfComplEq (qShift_hom_tower q A T)
    (by rw [← Scheme.IdealSheafData.comap_comp, baseChangeProjection_comp_baseChangeProjection])

@[simp] theorem qShiftPullbackCompEquiv_obj_sheaf
    (M : RelativeDifferenceConnection (qShift T qAT).hom
      (Scheme.IdealSheafData.comap IA (baseChangeProjection A T))) :
    ((qShiftPullbackCompEquiv q A T I).functor.obj M).sheaf = M.sheaf :=
  equivOfEqOfComplEq_obj_sheaf _ _ M

@[simp] theorem qShiftPullbackCompEquiv_map_hom
    {M N : RelativeDifferenceConnection (qShift T qAT).hom
      (Scheme.IdealSheafData.comap IA (baseChangeProjection A T))} (f : M ⟶ N) :
    ((qShiftPullbackCompEquiv q A T I).functor.map f).hom.hom =
      eqToHom (qShiftPullbackCompEquiv_obj_sheaf q A T M) ≫ f.hom.hom ≫
        eqToHom (qShiftPullbackCompEquiv_obj_sheaf q A T N).symm :=
  equivOfEqOfComplEq_map_hom _ _ f

@[simp] theorem qShiftPullbackCompEquiv_inverse_comp_forget :
    (qShiftPullbackCompEquiv q A T I).inverse ⋙
      forget (qShift T qAT).hom _ =
      forget (qShift T qT).hom (I.comap (baseChangeProjection R T)) := by
  rw [qShiftPullbackCompEquiv, equivOfEqOfComplEq_inverse, equivOfEqOfComplEq_functor_comp_forget]

@[simp] theorem qShiftPullbackCompEquiv_inverse_obj_sheaf
    (M : RelativeDifferenceConnection (qShift T qT).hom (I.comap (baseChangeProjection R T))) :
    ((qShiftPullbackCompEquiv q A T I).inverse.obj M).sheaf = M.sheaf :=
  equivOfEqOfComplEq_inverse_obj_sheaf _ _ M

@[simp] theorem qShiftPullbackCompEquiv_inverse_map_hom
    {M N : RelativeDifferenceConnection (qShift T qT).hom (I.comap (baseChangeProjection R T))}
    (f : M ⟶ N) :
    ((qShiftPullbackCompEquiv q A T I).inverse.map f).hom.hom =
      eqToHom (qShiftPullbackCompEquiv_inverse_obj_sheaf q A T M) ≫ f.hom.hom ≫
        eqToHom (qShiftPullbackCompEquiv_inverse_obj_sheaf q A T N).symm :=
  equivOfEqOfComplEq_inverse_map_hom _ _ f

@[simp] theorem qShiftPullbackCompEquiv_unitIso_hom_app_hom_hom
    (M : RelativeDifferenceConnection (qShift T qAT).hom
      (Scheme.IdealSheafData.comap IA (baseChangeProjection A T))) :
    ((qShiftPullbackCompEquiv q A T I).unitIso.hom.app M).hom.hom =
      eqToHom (by simp only [Functor.id_obj, Functor.comp_obj,
        qShiftPullbackCompEquiv_obj_sheaf, qShiftPullbackCompEquiv_inverse_obj_sheaf]) :=
  equivOfEqOfComplEq_unitIso_hom_app_hom_hom _ _ M

@[simp] theorem qShiftPullbackCompEquiv_unitIso_inv_app_hom_hom
    (M : RelativeDifferenceConnection (qShift T qAT).hom
      (Scheme.IdealSheafData.comap IA (baseChangeProjection A T))) :
    ((qShiftPullbackCompEquiv q A T I).unitIso.inv.app M).hom.hom =
      eqToHom (by simp only [Functor.id_obj, Functor.comp_obj,
        qShiftPullbackCompEquiv_obj_sheaf, qShiftPullbackCompEquiv_inverse_obj_sheaf]) :=
  equivOfEqOfComplEq_unitIso_inv_app_hom_hom _ _ M

@[simp] theorem qShiftPullbackCompEquiv_counitIso_hom_app_hom_hom
    (M : RelativeDifferenceConnection (qShift T qT).hom (I.comap (baseChangeProjection R T))) :
    ((qShiftPullbackCompEquiv q A T I).counitIso.hom.app M).hom.hom =
      eqToHom (by simp only [Functor.id_obj, Functor.comp_obj,
        qShiftPullbackCompEquiv_obj_sheaf, qShiftPullbackCompEquiv_inverse_obj_sheaf]) :=
  equivOfEqOfComplEq_counitIso_hom_app_hom_hom _ _ M

@[simp] theorem qShiftPullbackCompEquiv_counitIso_inv_app_hom_hom
    (M : RelativeDifferenceConnection (qShift T qT).hom (I.comap (baseChangeProjection R T))) :
    ((qShiftPullbackCompEquiv q A T I).counitIso.inv.app M).hom.hom =
      eqToHom (by simp only [Functor.id_obj, Functor.comp_obj,
        qShiftPullbackCompEquiv_obj_sheaf, qShiftPullbackCompEquiv_inverse_obj_sheaf]) :=
  equivOfEqOfComplEq_counitIso_inv_app_hom_hom _ _ M

/-- A horizontal map pulled back through an intermediate algebra agrees naturally
with its direct pullback after identifying the shifts and the poles. -/
def qShiftPullbackComp (I : (projectiveLine R).IdealSheafData) :
    qShiftPullback q A I ⋙ qShiftPullback qA T (I.comap (baseChangeProjection R A)) ⋙
      (qShiftPullbackCompEquiv q A T I).functor ≅ qShiftPullback q T I := by
  exact pullbackCompOfEq _ _ (baseChangeProjection_comp_qShift R A q)
    (baseChangeProjection_comp_qShift A T qA) (qShift_hom_tower q A T)
    (baseChangeProjection_comp_qShift R T q) (baseChangeProjection_comp_baseChangeProjection R A T)
    I

@[simp] theorem qShiftPullbackComp_hom_app_hom_hom :
    ((qShiftPullbackComp q A T I).hom.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, qShiftPullbackCompEquiv_obj_sheaf,
        qShiftPullback_obj_sheaf]) ≫
        (FiniteLocallyFreeSheaf.pullbackComp (baseChangeProjection A T)
          (baseChangeProjection R A)).hom.app E.sheaf ≫
        eqToHom (by simp only [Functor.comp_obj, qShiftPullback_obj_sheaf,
          baseChangeProjection_comp_baseChangeProjection]) :=
  pullbackCompOfEq_hom_app_hom_hom E _ _ (baseChangeProjection_comp_qShift R A q)
    (baseChangeProjection_comp_qShift A T qA) (qShift_hom_tower q A T)
    (baseChangeProjection_comp_qShift R T q) (baseChangeProjection_comp_baseChangeProjection R A T)

@[simp] theorem qShiftPullbackComp_inv_app_hom_hom :
    ((qShiftPullbackComp q A T I).inv.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, qShiftPullback_obj_sheaf,
        baseChangeProjection_comp_baseChangeProjection]) ≫
        (FiniteLocallyFreeSheaf.pullbackComp (baseChangeProjection A T)
          (baseChangeProjection R A)).inv.app E.sheaf ≫
        eqToHom (by simp only [Functor.comp_obj, qShiftPullbackCompEquiv_obj_sheaf,
          qShiftPullback_obj_sheaf]) :=
  pullbackCompOfEq_inv_app_hom_hom E _ _ (baseChangeProjection_comp_qShift R A q)
    (baseChangeProjection_comp_qShift A T qA) (qShift_hom_tower q A T)
    (baseChangeProjection_comp_qShift R T q) (baseChangeProjection_comp_baseChangeProjection R A T)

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
  exact pullbackCompOfEqForget _ _ (baseChangeProjection_comp_qShift R A q)
    (baseChangeProjection_comp_qShift A T qA) (qShift_hom_tower q A T)
    (baseChangeProjection_comp_qShift R T q) (baseChangeProjection_comp_baseChangeProjection R A T)
    I

@[simp] theorem qShiftPullbackCompForget_hom_app :
    (qShiftPullbackCompForget q A T I).hom.app E =
      eqToHom (by simp only [Functor.comp_obj, forget_obj, qShiftPullback_obj_sheaf]) ≫
        (FiniteLocallyFreeSheaf.pullbackComp (baseChangeProjection A T)
          (baseChangeProjection R A)).hom.app E.sheaf ≫
        eqToHom (by simp only [Functor.comp_obj, forget_obj, qShiftPullback_obj_sheaf,
          baseChangeProjection_comp_baseChangeProjection]) := by
  exact pullbackCompOfEqForget_hom_app E _ _ (baseChangeProjection_comp_qShift R A q)
    (baseChangeProjection_comp_qShift A T qA) (qShift_hom_tower q A T)
    (baseChangeProjection_comp_qShift R T q) (baseChangeProjection_comp_baseChangeProjection R A T)

@[simp] theorem qShiftPullbackCompForget_inv_app :
    (qShiftPullbackCompForget q A T I).inv.app E =
      eqToHom (by simp only [Functor.comp_obj, forget_obj, qShiftPullback_obj_sheaf,
        baseChangeProjection_comp_baseChangeProjection]) ≫
        (FiniteLocallyFreeSheaf.pullbackComp (baseChangeProjection A T)
          (baseChangeProjection R A)).inv.app E.sheaf ≫
        eqToHom (by simp only [Functor.comp_obj, forget_obj, qShiftPullback_obj_sheaf]) := by
  exact pullbackCompOfEqForget_inv_app E _ _ (baseChangeProjection_comp_qShift R A q)
    (baseChangeProjection_comp_qShift A T qA) (qShift_hom_tower q A T)
    (baseChangeProjection_comp_qShift R T q) (baseChangeProjection_comp_baseChangeProjection R A T)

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
