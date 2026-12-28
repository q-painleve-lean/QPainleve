/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Pullback.Basic
public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Evaluation
import QPainleve.AlgebraicGeometry.Sites.GlobalUnits

/-! # Evaluation of weight lines under pullback -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open CategoryTheory.Sheaf.Torsor
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Functor.LaxMonoidal

universe u

namespace AlgebraicGeometry.Scheme.Modules.WeightEvaluation

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}
    {G : Sheaf (J.over S) GrpCat.{u + 1}} {M : Type*} [Monoid M]
    (χ : WeightEvaluation G M) (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J)
    {U V : Over S} (a : V ⟶ U) (P : Sheaf.Torsor (G.over U))

local notation "F" => pullback a.left
local notation "χ₁" => χ.overScheme U
local notation "χ₂" => χ.overScheme V
local notation "P₁" => P.restrict (J.over U.left) U.iteratedSliceBackward
local notation "P₂" => Sheaf.Torsor.restrict (J.over V.left) V.iteratedSliceBackward
  (Functor.obj (Sheaf.Torsor.overMapPullback a) P)
local notation "D" => Over.map a.left

local notation "L" => WeightEvaluation.weightLine χ₁ hJ hZ
local notation "L'" => WeightEvaluation.weightLine χ₂ hJ hZ
local notation "c" => weightPullbackIso χ hJ hZ a P

variable (m : M)

/-- A comparison of weight lines preserves the section evaluating to one
whenever the evaluation coordinates agree at corresponding origins. -/
theorem evaluation_inv_weightPullbackIso
    (e : L m P₁ ≅ 𝟙_ U.left.Modules) (e' : L' m P₂ ≅ 𝟙_ V.left.Modules)
    (h : ∀ (T : Over V.left) (p : (P₂).sheaf.obj.obj (op T)),
      (((χ₂).evaluationEquiv hJ hZ m P₂).symm e').app T p =
      (((χ₁).evaluationEquiv hJ hZ m P₁).symm e).app ((D).obj T) (mapOrigin a P T p)) :
    e'.inv ≫ (c m).hom = ε F ≫ (F).map e.inv := by
  have he : (c m).hom ≫ (F).map e.hom = e'.hom ≫ ε F := by
    refine characterLine_hom_ext hZ ((χ₂).character hJ m) P₂ _ _ fun T p ↦ ?_
    have h₁ := (χ₁).frame_evaluationEquiv hJ hZ m P₁
      (((χ₁).evaluationEquiv hJ hZ m P₁).symm e) ((D).obj T) (mapOrigin a P T p)
    have h₂ := (χ₂).frame_evaluationEquiv hJ hZ m P₂
      (((χ₂).evaluationEquiv hJ hZ m P₂).symm e') T p
    rw [Equiv.apply_symm_apply] at h₁ h₂
    erw [Functor.map_comp, Functor.map_comp, ← Category.assoc, frame_weightPullbackIso,
      ← compareFrame_comp, h₁, ← h T p, ← Category.assoc, h₂]
    erw [← Category.comp_id (globalSectionsSmul _ _), compareFrame_smul, compareFrame_id]
  apply (cancel_mono ((F).map e.hom)).mp
  rw [Category.assoc, he, Iso.inv_hom_id_assoc, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- Evaluation commutes with pullback, using the canonical comparison of tensor units. -/
@[simp] theorem evaluationEquiv_pullUnit (t : (χ₁).EquivariantUnit m P₁) :
    (χ₂).evaluationEquiv hJ hZ m P₂ (χ.pullUnit a P m t) =
      (c m) ≪≫ (F).mapIso ((χ₁).evaluationEquiv hJ hZ m P₁ t) ≪≫ pullbackObjUnitIso a.left := by
  apply Iso.ext_inv
  apply (cancel_mono (c m).hom).mp
  rw [Iso.trans_inv, Iso.trans_inv,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.mapIso_inv, ← pullback_ε]
  apply evaluation_inv_weightPullbackIso
  intro T p
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, pullUnit_app]

/-- Reading coordinates of a pulled-back trivialization pulls back its equivariant unit. -/
@[simp] theorem evaluationEquiv_symm_weightPullbackIso
    (e : L m P₁ ≅ 𝟙_ U.left.Modules) :
    ((χ₂).evaluationEquiv hJ hZ m P₂).symm
        ((c m) ≪≫ (F).mapIso e ≪≫ pullbackObjUnitIso a.left) =
      χ.pullUnit a P m (((χ₁).evaluationEquiv hJ hZ m P₁).symm e) := by
  rw [Equiv.symm_apply_eq, evaluationEquiv_pullUnit, Equiv.apply_symm_apply]

/-- Pullback of a trivialization can be checked on the values at local origins. -/
theorem evaluation_weightPullbackIso_iff
    (e : L m P₁ ≅ 𝟙_ U.left.Modules) (e' : L' m P₂ ≅ 𝟙_ V.left.Modules) :
    (c m).hom ≫ (F).map e.hom = e'.hom ≫ ε F ↔
      ∀ (T : Over V.left) (p : (P₂).sheaf.obj.obj (op T)),
        (((χ₂).evaluationEquiv hJ hZ m P₂).symm e').app T p =
        (((χ₁).evaluationEquiv hJ hZ m P₁).symm e).app ((D).obj T) (mapOrigin a P T p) := by
  obtain ⟨t, rfl⟩ := ((χ₁).evaluationEquiv hJ hZ m P₁).surjective e
  obtain ⟨s, rfl⟩ := ((χ₂).evaluationEquiv hJ hZ m P₂).surjective e'
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have he : ((χ₂).evaluationEquiv hJ hZ m P₂ (χ.pullUnit a P m t)).hom ≫ ε F =
      (c m).hom ≫ (F).map ((χ₁).evaluationEquiv hJ hZ m P₁ t).hom := by
    rw [evaluationEquiv_pullUnit, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, Category.assoc, pullback_ε, Iso.hom_inv_id, Category.comp_id]
  rw [← he, cancel_mono]
  constructor
  · intro h T p
    have H := ((χ₂).evaluationEquiv hJ hZ m P₂).injective (Iso.ext h)
    rw [← H, pullUnit_app]
  · intro h
    rw [show s = χ.pullUnit a P m t by
      apply EquivariantUnit.ext
      funext T p
      rw [pullUnit_app, h]]

end AlgebraicGeometry.Scheme.Modules.WeightEvaluation
