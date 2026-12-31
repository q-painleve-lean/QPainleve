/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Diagram.UnitLine
public import QPainleve.CategoryTheory.Limits.Shapes.Pullback.Categorical.CostructuredArrow
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-! # Relative trivializations of a line on a family -/

public noncomputable section

open CategoryTheory Bicategory MonoidalCategory TauCeti.AlgebraicGeometry TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {J K : Type*} [Category* J] [Category* K] {X : J ⥤ Scheme.{u}}
    {Y : K ⥤ J} {F : LocallyDiscrete Kᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (L : F ⟶ Y.op.toPseudofunctor.comp (linesOn X).fullsubcategory.core)

local notation "p" => unitLine X Y
local notation "𝓛" i:arg => Core
  (InvertibleSheaf (X.obj (Y.obj (Opposite.unop (LocallyDiscrete.as i)))))

/-- The family of objects equipped with a trivialization of their line, over
a change of indexing category. -/
abbrev lineFrames := twoFiberProduct.{u+1,u} L (p)

namespace lineFrames

local notation "E" => lineFrames L

/-- Compute a fibre using any chosen model for the line functor on that fibre. -/
def fiberEquivalence (i : LocallyDiscrete Kᵒᵖ) {G : F.obj i ⥤ 𝓛 i}
    (e : G ≅ (L.app i).toFunctor) :
    (E).obj i ≌ CostructuredArrow G (𝟙_ (𝓛 i)) :=
  Limits.CategoricalPullback.equivCostructuredArrow (D := 𝓛 i)
    (P := terminal.{u+1,u}.obj i) e
    (eqToIso (unitLine_app_toFunctor X Y i)) default
    (fun x ↦ eqToIso (Subsingleton.elim x default)) (fun _ _ ↦ inferInstance)

variable {i j : LocallyDiscrete Kᵒᵖ}

local notation "D" => Y.op.toPseudofunctor.comp
  (Pseudofunctor.core (Pseudofunctor.ObjectProperty.fullsubcategory (linesOn X)))

/-- The pullback frame is obtained by pulling back the trivialization between the
naturality comparison for the line and the inverse unit comparison. -/
@[simp↓] theorem map_obj_iso_hom (a : i ⟶ j) (M : (E).obj i) :
    (((E).map a).toFunctor.obj M).iso.hom =
      (L.naturality a).hom.toNatTrans.app M.fst ≫
        ((D).map a).toFunctor.map M.iso.hom ≫
          (Core.isoMk (Functor.Monoidal.εIso (InvertibleSheaf.pullback
            (X.map (Y.map a.as.unop))))).inv := by
  erw [twoFiberProduct.map_obj_iso', twoFiberProduct.mapIso_hom]
  erw [unitLine_naturality_inv_app]
  rfl

/-- The inverse trivialization pulls back using the forward unit comparison. -/
@[simp↓] theorem map_obj_iso_inv (a : i ⟶ j) (M : (E).obj i) :
    (((E).map a).toFunctor.obj M).iso.inv =
      (Core.isoMk (Functor.Monoidal.εIso (InvertibleSheaf.pullback
        (X.map (Y.map a.as.unop))))).hom ≫
        ((D).map a).toFunctor.map M.iso.inv ≫
          (L.naturality a).inv.toNatTrans.app M.fst := by
  rw [twoFiberProduct.map_obj_iso']
  unfold twoFiberProduct.mapIso
  erw [Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, Iso.app_hom,
    Cat.Hom.toNatIso_hom, unitLine_naturality_hom_app, Category.assoc]

section

variable (i : LocallyDiscrete Kᵒᵖ)
    {G : F.obj i ⥤ Core (InvertibleSheaf (X.obj (Y.obj i.as.unop)))}
    (e : G ≅ (L.app i).toFunctor)

local notation "φ" => fiberEquivalence L i e

open Limits.CategoricalPullback

local notation "t" => eqToIso (unitLine_app_toFunctor X Y i)

@[simp] theorem fiberEquivalence_functor_obj_left (M : (E).obj i) :
    ((φ).functor.obj M).left = M.fst :=
  equivCostructuredArrow_functor_obj_left e (t) _ _ _ M

/-- In a chosen model of the line, the frame is the trivialization
precomposed with the comparison to the actual line. -/
@[simp] theorem fiberEquivalence_functor_obj_hom (M : (E).obj i) :
    ((φ).functor.obj M).hom =
      eqToHom (congrArg G.obj (fiberEquivalence_functor_obj_left L i e M)) ≫
        e.hom.app M.fst ≫ M.iso.hom := by
  unfold fiberEquivalence
  erw [equivCostructuredArrow_functor_obj_hom, eqToIso.hom, eqToHom_app, eqToHom_refl,
    Category.comp_id]
  rfl

@[simp] theorem fiberEquivalence_functor_map_left {M N : (E).obj i} (f : M ⟶ N) :
    ((φ).functor.map f).left =
      eqToHom (fiberEquivalence_functor_obj_left L i e M) ≫ f.fst ≫
        eqToHom (fiberEquivalence_functor_obj_left L i e N).symm :=
  equivCostructuredArrow_functor_map_left e (t) _ _ _ f

@[simp] theorem fiberEquivalence_inverse_obj_fst (M : CostructuredArrow G (𝟙_ (𝓛 i))) :
    ((φ).inverse.obj M).fst = M.left :=
  equivCostructuredArrow_inverse_obj_fst e (t) _ _ _ M

/-- Returning from a model of the line transports its frame along the
inverse comparison. -/
@[simp] theorem fiberEquivalence_inverse_obj_iso_hom
    (M : CostructuredArrow G (𝟙_ (𝓛 i))) :
    ((φ).inverse.obj M).iso.hom =
      eqToHom (congrArg (L.app i).toFunctor.obj (fiberEquivalence_inverse_obj_fst L i e M)) ≫
        e.inv.app M.left ≫ M.hom := by
  unfold fiberEquivalence
  erw [equivCostructuredArrow_inverse_obj_iso_hom e (t), eqToIso.inv, eqToHom_app]
  erw [eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem fiberEquivalence_inverse_obj_iso_inv
    (M : CostructuredArrow G (𝟙_ (𝓛 i))) :
    ((φ).inverse.obj M).iso.inv =
      inv M.hom ≫ e.hom.app M.left ≫
        eqToHom (congrArg (L.app i).toFunctor.obj
          (fiberEquivalence_inverse_obj_fst L i e M)).symm := by
  unfold fiberEquivalence
  erw [equivCostructuredArrow_inverse_obj_iso_inv e (t), eqToIso.hom, eqToHom_app]
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

@[simp] theorem fiberEquivalence_inverse_obj_snd (M : CostructuredArrow G (𝟙_ (𝓛 i))) :
    ((φ).inverse.obj M).snd = default :=
  equivCostructuredArrow_inverse_obj_snd e (t) _ _ _ M

@[simp] theorem fiberEquivalence_inverse_map_snd {M N : CostructuredArrow G (𝟙_ (𝓛 i))}
    (f : M ⟶ N) :
    ((φ).inverse.map f).snd =
      eqToHom ((fiberEquivalence_inverse_obj_snd L i e M).trans
        (fiberEquivalence_inverse_obj_snd L i e N).symm) :=
  equivCostructuredArrow_inverse_map_snd e (t) _ _ _ f

@[simp] theorem fiberEquivalence_unitIso_hom_app_snd (M : (E).obj i) :
    ((φ).unitIso.hom.app M).snd =
      eqToHom ((Unique.eq_default M.snd).trans
        (fiberEquivalence_inverse_obj_snd L i e ((φ).functor.obj M)).symm) :=
  (equivCostructuredArrow_unitIso_hom_app_snd e (t) _ _ _ M).trans
    (eqToHom_trans (Unique.eq_default M.snd) _)

@[simp] theorem fiberEquivalence_unitIso_inv_app_snd (M : (E).obj i) :
    ((φ).unitIso.inv.app M).snd =
      eqToHom ((fiberEquivalence_inverse_obj_snd L i e ((φ).functor.obj M)).trans
        (Unique.eq_default M.snd).symm) :=
  (equivCostructuredArrow_unitIso_inv_app_snd e (t) _ _ _ M).trans
    (eqToHom_trans _ (Unique.eq_default M.snd).symm)

@[simp↓] theorem fiberEquivalence_inverse_comp_snd :
    (φ).inverse ⋙ ((twoFiberProduct.snd.{u+1,u} L (p)).app i).toFunctor =
      (Functor.const _).obj default :=
  equivCostructuredArrow_inverse_comp_π₂ e (t) _ _ _

@[simp] theorem fiberEquivalence_inverse_map_fst {M N : CostructuredArrow G (𝟙_ (𝓛 i))}
    (f : M ⟶ N) :
    ((φ).inverse.map f).fst =
      eqToHom (fiberEquivalence_inverse_obj_fst L i e M) ≫ f.left ≫
        eqToHom (fiberEquivalence_inverse_obj_fst L i e N).symm :=
  equivCostructuredArrow_inverse_map_fst e (t) _ _ _ f

@[simp] theorem fiberEquivalence_unitIso_hom_app_fst (M : (E).obj i) :
    ((φ).unitIso.hom.app M).fst =
      eqToHom ((fiberEquivalence_inverse_obj_fst L i e
        ((φ).functor.obj M)).trans (fiberEquivalence_functor_obj_left L i e M)).symm :=
  equivCostructuredArrow_unitIso_hom_app_fst e (t) _ _ _ M

@[simp] theorem fiberEquivalence_unitIso_inv_app_fst (M : (E).obj i) :
    ((φ).unitIso.inv.app M).fst =
      eqToHom ((fiberEquivalence_inverse_obj_fst L i e
        ((φ).functor.obj M)).trans (fiberEquivalence_functor_obj_left L i e M)) :=
  equivCostructuredArrow_unitIso_inv_app_fst e (t) _ _ _ M

@[simp] theorem fiberEquivalence_counitIso_hom_app_left (M : CostructuredArrow G (𝟙_ (𝓛 i))) :
    ((φ).counitIso.hom.app M).left =
      eqToHom ((fiberEquivalence_functor_obj_left L i e
        ((φ).inverse.obj M)).trans (fiberEquivalence_inverse_obj_fst L i e M)) :=
  equivCostructuredArrow_counitIso_hom_app_left e (t) _ _ _ M

@[simp] theorem fiberEquivalence_counitIso_inv_app_left (M : CostructuredArrow G (𝟙_ (𝓛 i))) :
    ((φ).counitIso.inv.app M).left =
      eqToHom ((fiberEquivalence_functor_obj_left L i e
        ((φ).inverse.obj M)).trans (fiberEquivalence_inverse_obj_fst L i e M)).symm :=
  equivCostructuredArrow_counitIso_inv_app_left e (t) _ _ _ M

@[simp] theorem fiberEquivalence_functor_comp_proj :
    (φ).functor ⋙ CostructuredArrow.proj _ _ =
      ((twoFiberProduct.fst.{u+1,u} L (p)).app i).toFunctor :=
  equivCostructuredArrow_functor_comp_proj e (t) _ _ _

@[simp↓] theorem fiberEquivalence_inverse_comp_fst :
    (φ).inverse ⋙ ((twoFiberProduct.fst.{u+1,u} L (p)).app i).toFunctor =
      CostructuredArrow.proj _ _ :=
  equivCostructuredArrow_inverse_comp_π₁ e (t) _ _ _

end

end lineFrames

end AlgebraicGeometry.Scheme.Modules
