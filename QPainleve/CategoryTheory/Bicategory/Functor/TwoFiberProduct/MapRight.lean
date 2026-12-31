/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import all TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

/-! # The right-leg comparison as a pullback projection

For a triangle commuting up to isomorphism, the square of right projections
is a 2-pullback. We use the defining components of Tau Ceti’s opaque
comparison here to compute the projection isomorphisms. -/

public section

open CategoryTheory Opposite Bicategory Limits
open CategoryTheory.Pseudofunctor.StrongTrans

universe u v w z

namespace TauCeti.Stack.twoFiberProduct

variable {C : Type u} [Category.{v} C]
    {F G G' H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, max z w}}
    (α : F ⟶ H) {β' : G' ⟶ H} {β : G ⟶ H} (κ : G' ⟶ G) (e : β' ≅ κ ≫ β)

/-- The comparison leaves the left object unchanged. -/
@[simp]
lemma mapRight_app_obj_fst (U : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct α β').obj U) :
    (((mapRight α κ e).app U).toFunctor.obj x).fst = x.fst := (rfl)

/-- The comparison applies the given functor to the right object. -/
@[simp]
lemma mapRight_app_obj_snd (U : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct α β').obj U) :
    (((mapRight α κ e).app U).toFunctor.obj x).snd = (κ.app U).toFunctor.obj x.snd := (rfl)

/-- The configuration identification is the given one followed by the triangle. -/
@[simp]
lemma mapRight_app_obj_iso_hom (U : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct α β').obj U) :
    (((mapRight α κ e).app U).toFunctor.obj x).iso.hom =
      eqToHom (congrArg (α.app U).toFunctor.obj (mapRight_app_obj_fst α κ e U x)) ≫
        x.iso.hom ≫ (e.hom.as.app U).toNatTrans.app x.snd ≫
        eqToHom (congrArg (β.app U).toFunctor.obj (mapRight_app_obj_snd α κ e U x).symm) := by
  change ((mapRightSquareIso α κ e).hom.as.app U).toNatTrans.app x =
    𝟙 _ ≫ x.iso.hom ≫ (e.hom.as.app U).toNatTrans.app x.snd ≫ 𝟙 _
  rw [mapRightSquareIso_hom_app, Category.id_comp, Category.comp_id]

/-- The inverse configuration identification first undoes the triangle. -/
@[simp]
lemma mapRight_app_obj_iso_inv (U : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct α β').obj U) :
    (((mapRight α κ e).app U).toFunctor.obj x).iso.inv =
      eqToHom (congrArg (β.app U).toFunctor.obj (mapRight_app_obj_snd α κ e U x)) ≫
        (e.inv.as.app U).toNatTrans.app x.snd ≫ x.iso.inv ≫
        eqToHom (congrArg (α.app U).toFunctor.obj (mapRight_app_obj_fst α κ e U x).symm) := by
  change ((𝟙 _ ≫ (e.inv.as.app U).toNatTrans.app x.snd) ≫ x.iso.inv) =
    𝟙 _ ≫ (e.inv.as.app U).toNatTrans.app x.snd ≫ x.iso.inv ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- The comparison preserves the first component of an arrow. -/
@[simp]
lemma mapRight_app_map_fst (U : LocallyDiscrete Cᵒᵖ) {x y : (twoFiberProduct α β').obj U}
    (f : x ⟶ y) :
    (((mapRight α κ e).app U).toFunctor.map f).fst =
      eqToHom (mapRight_app_obj_fst α κ e U x) ≫ f.fst ≫
        eqToHom (mapRight_app_obj_fst α κ e U y).symm := by
  change f.fst = 𝟙 _ ≫ f.fst ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The comparison applies the given functor to the second component of an arrow. -/
@[simp]
lemma mapRight_app_map_snd (U : LocallyDiscrete Cᵒᵖ) {x y : (twoFiberProduct α β').obj U}
    (f : x ⟶ y) :
    (((mapRight α κ e).app U).toFunctor.map f).snd =
      eqToHom (mapRight_app_obj_snd α κ e U x) ≫ (κ.app U).toFunctor.map f.snd ≫
        eqToHom (mapRight_app_obj_snd α κ e U y).symm := by
  change (κ.app U).toFunctor.map f.snd = 𝟙 _ ≫ (κ.app U).toFunctor.map f.snd ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The left projection isomorphism acts by the identity on the left object. -/
@[simp]
lemma mapRightCompFst_hom_app (U : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct α β').obj U) :
    ((mapRightCompFst α κ e).hom.as.app U).toNatTrans.app x =
      eqToHom (mapRight_app_obj_fst α κ e U x) := (rfl)

/-- The inverse projection transports the left object back to the comparison. -/
@[simp]
lemma mapRightCompFst_inv_app (U : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct α β').obj U) :
    ((mapRightCompFst α κ e).inv.as.app U).toNatTrans.app x =
      eqToHom (mapRight_app_obj_fst α κ e U x).symm := (rfl)

/-- The right projection isomorphism acts by the identity on the image object. -/
@[simp]
lemma mapRightCompSnd_hom_app (U : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct α β').obj U) :
    ((mapRightCompSnd α κ e).hom.as.app U).toNatTrans.app x =
      eqToHom (mapRight_app_obj_snd α κ e U x) := (rfl)

/-- The inverse right projection transports the image object back to the comparison. -/
@[simp]
lemma mapRightCompSnd_inv_app (U : LocallyDiscrete Cᵒᵖ) (x : (twoFiberProduct α β').obj U) :
    ((mapRightCompSnd α κ e).inv.as.app U).toNatTrans.app x =
      eqToHom (mapRight_app_obj_snd α κ e U x).symm := (rfl)

/-- The comparison to the iterated pullback, retaining the original right object. -/
def mapRightToPullback : twoFiberProduct α β' ⟶ twoFiberProduct κ (fst β α) :=
  lift κ (fst β α) (snd α β') (mapRight α κ e ≫ swap α β)
    ((mapRightCompSnd α κ e).symm ≪≫
      whiskerLeftIso _ (swapCompFst α β).symm ≪≫ (α_ _ _ _).symm)

/-- The first projection recovers the original right object. -/
def mapRightToPullbackCompFst :
    mapRightToPullback α κ e ≫ fst κ (fst β α) ≅ snd α β' :=
  liftCompFst _ _ _ _ _

/-- Projecting the iterated pullback gives the original comparison with factors swapped. -/
def mapRightToPullbackCompSnd :
    mapRightToPullback α κ e ≫ snd κ (fst β α) ≅ mapRight α κ e ≫ swap α β :=
  liftCompSnd _ _ _ _ _

/-- The comparison carries the structure cell of the iterated pullback to
the square pasted from the right projection and the exchange of factors. -/
@[reassoc]
lemma whiskerLeft_mapRightToPullback_iso_hom :
    mapRightToPullback α κ e ◁ (iso κ (fst β α)).hom =
      (α_ _ _ _).inv ≫ (mapRightToPullbackCompFst α κ e).hom ▷ κ ≫
        ((mapRightCompSnd α κ e).symm ≪≫
          whiskerLeftIso _ (swapCompFst α β).symm ≪≫ (α_ _ _ _).symm).hom ≫
        (mapRightToPullbackCompSnd α κ e).inv ▷ (fst β α) ≫ (α_ _ _ _).hom :=
  whiskerLeft_lift_iso_hom κ (fst β α) (snd α β') (mapRight α κ e ≫ swap α β)
    ((mapRightCompSnd α κ e).symm ≪≫
      whiskerLeftIso _ (swapCompFst α β).symm ≪≫ (α_ _ _ _).symm)

/-- The right-leg square is a 2-pullback. Fibrewise the comparison changes the
triangle by `e`, swaps the factors and applies inverse pullback pasting. -/
instance isEquivalence_mapRightToPullback_app (U : LocallyDiscrete Cᵒᵖ) :
    ((mapRightToPullback α κ e).app U).toFunctor.IsEquivalence := by
  let L := mapRight α (𝟙 G') (e ≪≫ (λ_ (κ ≫ β)).symm)
  let P := CategoricalPullback.pullbackRightPullbackFstEquiv
    (β.app U).toFunctor (α.app U).toFunctor (κ.app U).toFunctor
  let T := (L.app U).toFunctor ⋙ ((swap α (κ ≫ β)).app U).toFunctor ⋙ P.inverse
  have hT : T.IsEquivalence := by
    have : ((𝟙 G' : G' ⟶ G').app U).toFunctor.IsEquivalence :=
      inferInstanceAs (𝟭 (G'.obj U)).IsEquivalence
    have hL : (L.app U).toFunctor.IsEquivalence := isEquivalence_mapRight_app α _ _ U
    have hS := isEquivalence_swap_app α (κ ≫ β) U
    have hP : P.inverse.IsEquivalence := by infer_instance
    refine @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hL ?_
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hS hP
  suffices T ≅ ((mapRightToPullback α κ e).app U).toFunctor from
    (Functor.isEquivalence_iff_of_iso this).mp hT
  refine NatIso.ofComponents (fun x ↦ CategoricalPullback.mkIso (Iso.refl _)
    (CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_) ?_
  · change (β.app U).toFunctor.map (𝟙 _) ≫ _ = _ ≫ (α.app U).toFunctor.map (𝟙 _)
    erw [Functor.map_id, Category.id_comp, Functor.map_id, Category.comp_id]
    change ((mapRightSquareIso α κ e).inv.as.app U).toNatTrans.app x =
      ((mapRightSquareIso α (𝟙 G') (e ≪≫ (λ_ (κ ≫ β)).symm)).inv.as.app U).toNatTrans.app x
    change ((𝟙 _ ≫ (e.inv.as.app U).toNatTrans.app x.snd) ≫ x.iso.inv) =
      (𝟙 _ ≫ (𝟙 _ ≫ (e.inv.as.app U).toNatTrans.app x.snd)) ≫ x.iso.inv
    simp only [Category.id_comp]
  · change (κ.app U).toFunctor.map (𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _ ≫ 𝟙 _
    simp
  · intro x y f
    apply CategoricalPullback.hom_ext
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · apply CategoricalPullback.hom_ext
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact (Category.comp_id _).trans (Category.id_comp _).symm

end TauCeti.Stack.twoFiberProduct
