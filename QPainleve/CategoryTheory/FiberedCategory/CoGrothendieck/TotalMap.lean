/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Tower

/-! # Maps of total families over the original base -/

public noncomputable section

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open CategoryTheory.Functor Opposite Bicategory BasedCategory StrongTrans

universe u v u₁ v₁ u₂ v₂

variable {S : Type u} [Category.{v} S] (F : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{v₁, u₁})
    {G H : LocallyDiscrete (∫ᶜ F)ᵒᵖ ⥤ᵖ Cat.{v₂, u₂}} (η : G ⟶ H)

/-- The induced map of total categories over the original base. -/
abbrev towerMap : ofFunctor (towerForget F G) ⥤ᵇ ofFunctor (towerForget F H) where
  toFunctor := map η
  w := rfl

instance : (towerMap F η).IsCartesian where
  isCartesian_map f φ h := by
    have hc : (towerForget F G).IsCartesian f φ := h
    obtain ⟨h₁, h₂⟩ := (isStronglyCartesian_tower_iff (forget G) (forget F) f φ).mp
      (IsFibered.isStronglyCartesian_of_isCartesian (towerForget F G) f φ)
    have : (forget G).IsStronglyCartesian φ.base φ := h₁
    have := (isStronglyCartesian_tower_iff (forget H) (forget F) f ((map η).map φ)).mpr
      ⟨isStronglyCartesian_map_map η φ, h₂⟩
    exact inferInstanceAs ((forget H ⋙ forget F).IsCartesian f ((map η).map φ))

private instance (K : LocallyDiscrete (∫ᶜ F)ᵒᵖ ⥤ᵖ Cat.{v₂, u₂}) :
    (ofFunctor (towerForget F K)).p.IsFibered :=
  inferInstanceAs (towerForget F K).IsFibered

/-- Apply a transformation to the additional data over each parameter. -/
def totalFamilyMap : totalFamily F G ⟶ totalFamily F H :=
  (towerMap F η).pseudofunctorStrongTrans (towerCleavage F G) (towerCleavage F H)

@[simp] theorem totalFamilyMap_app (U : LocallyDiscrete Sᵒᵖ) :
    (totalFamilyMap F η).app U = ((towerMap F η).fiberFunctor U.as.unop).toCatHom := by rfl

@[simp] theorem totalFamilyMap_naturality {X Y : LocallyDiscrete Sᵒᵖ} (f : X ⟶ Y) :
    (totalFamilyMap F η).naturality f =
      eqToIso (by rw [totalFamilyMap_app]; rfl) ≪≫
        Cat.Hom.isoMk ((towerMap F η).fiberFunctorPullbackIso
          (towerCleavage F G) (towerCleavage F H) f.as.unop).symm ≪≫
        eqToIso (by rw [totalFamilyMap_app]; rfl) := by
  unfold totalFamilyMap
  erw [BasedFunctor.pseudofunctorStrongTrans_naturality]
  apply Iso.ext
  erw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id]

section Projection

variable (A : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{max v v₁ v₂, max u u₁ u₂})
    {B C : LocallyDiscrete (∫ᶜ A)ᵒᵖ ⥤ᵖ Cat.{v₂, u₂}} (α : B ⟶ C)

private theorem totalFamilyMap_comp_towerStrongTrans :
    totalFamilyMap A α ≫ (cleavage C).towerStrongTrans (cleavage A) =
      (cleavage B).towerStrongTrans (cleavage A) := by
  let : (ofFunctor (forget A)).p.IsFibered := inferInstanceAs (forget A).IsFibered
  rw [Cleavage.towerStrongTrans_eq, Cleavage.towerStrongTrans_eq]
  refine StrongTrans.ext (fun i ↦ rfl) fun {i j} f ↦ heq_of_eq ?_
  apply Iso.ext
  apply (Iso.inv_eq_inv _ _).mp
  ext X
  erw [StrongTrans.comp_naturality_inv_app]
  exact ((towerMap A α).fiberFunctorPullbackIso_comp_hom_app (towerCleavage A B)
    (towerCleavage A C) (towerProjection (forget C) (forget A)) (cleavage A) f.as.unop X).symm

theorem totalFamilyMap_comp_totalProjection :
    totalFamilyMap A α ≫ totalProjection.{u, v, u₁, v₁, u₂, v₂} A C =
      totalProjection.{u, v, u₁, v₁, u₂, v₂} A B := by
  rw [totalProjection_eq, totalProjection_eq]
  erw [← totalFamilyMap_comp_towerStrongTrans.{u, v, u₁, v₁, u₂, v₂} A α]
  refine StrongTrans.ext (fun i ↦ rfl) fun {i j} f ↦ heq_of_eq ?_
  apply Iso.ext
  ext X
  erw [StrongTrans.comp_naturality_hom_app, StrongTrans.comp_naturality_hom_app,
    StrongTrans.comp_naturality_hom_app, StrongTrans.comp_naturality_hom_app]
  erw [Functor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- Applying the transformation preserves the parameter over the test site. -/
def totalFamilyMapCompProjectionIso :
    totalFamilyMap A α ≫ totalProjection.{u, v, u₁, v₁, u₂, v₂} A C ≅
      totalProjection.{u, v, u₁, v₁, u₂, v₂} A B :=
  eqToIso (totalFamilyMap_comp_totalProjection.{u, v, u₁, v₁, u₂, v₂} A α)

variable (U : LocallyDiscrete Sᵒᵖ) (X : (totalFamily A B).obj U)

@[simp] theorem totalFamilyMapCompProjectionIso_hom_app :
    ((totalFamilyMapCompProjectionIso.{u, v, u₁, v₁, u₂, v₂} A α).hom.as.app U).toNatTrans.app X =
      eqToHom (congrArg (fun t ↦ (t.app U).toFunctor.obj X)
        (totalFamilyMap_comp_totalProjection.{u, v, u₁, v₁, u₂, v₂} A α)) := by
  rw [totalFamilyMapCompProjectionIso, eqToIso.hom, StrongTrans.eqToHom_as_app, Cat.eqToHom_app]

@[simp] theorem totalFamilyMapCompProjectionIso_inv_app :
    ((totalFamilyMapCompProjectionIso.{u, v, u₁, v₁, u₂, v₂} A α).inv.as.app U).toNatTrans.app X =
      eqToHom (congrArg (fun t ↦ (t.app U).toFunctor.obj X)
        (totalFamilyMap_comp_totalProjection.{u, v, u₁, v₁, u₂, v₂} A α).symm) := by
  rw [totalFamilyMapCompProjectionIso, eqToIso.inv, StrongTrans.eqToHom_as_app, Cat.eqToHom_app]

end Projection

end CategoryTheory.Pseudofunctor.CoGrothendieck
