/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Categorical fibres as costructured arrows

A point of a category can be presented by a functor from a thin category with a chosen object
to which every object is isomorphic.
If every arrow to the point from the image of the given functor is invertible, the
categorical fibre is the ordinary category of costructured arrows. The comparison
isomorphisms allow both functors in the pullback to be replaced by their chosen models.
-/

public noncomputable section

namespace CategoryTheory.Limits.CategoricalPullback

variable {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Quiver.IsThin P] {F G : C ⥤ D} {p : P ⥤ D} {T : D}

/-- A categorical fibre over a point is the costructured arrow category if every
arrow from the image to that point is invertible. This applies in particular to
any functor with groupoid codomain. -/
def equivCostructuredArrow (e : G ≅ F) (t : p ≅ (Functor.const P).obj T)
    (P₀ : P) (w : ∀ X : P, X ≅ P₀)
    (h : ∀ (X : C) (f : G.obj X ⟶ T), IsIso f) :
    CategoricalPullback F p ≌ CostructuredArrow G T where
  functor :=
    { obj x := CostructuredArrow.mk (e.hom.app x.fst ≫ x.iso.hom ≫ t.hom.app x.snd)
      map {X Y} f := CostructuredArrow.homMk f.fst (by
        dsimp
        rw [e.hom.naturality_assoc, f.w_assoc, t.hom.naturality]
        simp)
      map_id _ := CostructuredArrow.hom_ext _ _ rfl
      map_comp _ _ := CostructuredArrow.hom_ext _ _ rfl }
  inverse :=
    { obj x :=
        letI := h _ x.hom
        ⟨x.left, P₀, (e.app x.left).symm ≪≫ asIso x.hom ≪≫ (t.app P₀).symm⟩
      map f := ⟨f.left, 𝟙 _, by
        dsimp
        rw [e.inv.naturality_assoc, CostructuredArrow.w_assoc]
        simp⟩
      map_id _ := hom_ext rfl (Subsingleton.elim _ _)
      map_comp _ _ := hom_ext rfl (Subsingleton.elim _ _) }
  unitIso := NatIso.ofComponents
    (fun x ↦ mkIso (Iso.refl _) (w x.snd) (by
      suffices hw : t.hom.app x.snd ≫ t.inv.app P₀ = p.map (w x.snd).hom by simp [hw]
      apply (cancel_mono (t.hom.app P₀)).mp
      rw [Category.assoc, Iso.inv_hom_id_app, t.hom.naturality]
      rfl))
    (fun _ ↦ hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Subsingleton.elim _ _))
  counitIso := NatIso.ofComponents
    (fun x ↦ CostructuredArrow.isoMk (Iso.refl _) (by simp))
    (fun _ ↦ CostructuredArrow.hom_ext _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  functor_unitIso_comp _ := CostructuredArrow.hom_ext _ _ (Category.id_comp _)

variable (e : G ≅ F) (t : p ≅ (Functor.const P).obj T)
    (P₀ : P) (w : ∀ X : P, X ≅ P₀)
    (h : ∀ (X : C) (f : G.obj X ⟶ T), IsIso f)

local notation "E" => equivCostructuredArrow e t P₀ w h

@[simp] theorem equivCostructuredArrow_functor_obj_left (M : CategoricalPullback F p) :
    ((E).functor.obj M).left = M.fst := by rfl

@[simp] theorem equivCostructuredArrow_functor_obj_hom (M : CategoricalPullback F p) :
    ((E).functor.obj M).hom =
      eqToHom (congrArg G.obj (equivCostructuredArrow_functor_obj_left e t P₀ w h M)) ≫
        e.hom.app M.fst ≫ M.iso.hom ≫ t.hom.app M.snd := by
  erw [eqToHom_refl, Category.id_comp]
  rfl

@[simp] theorem equivCostructuredArrow_functor_map_left
    {M N : CategoricalPullback F p} (f : M ⟶ N) :
    ((E).functor.map f).left =
      eqToHom (equivCostructuredArrow_functor_obj_left e t P₀ w h M) ≫ f.fst ≫
        eqToHom (equivCostructuredArrow_functor_obj_left e t P₀ w h N).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem equivCostructuredArrow_inverse_obj_fst (M : CostructuredArrow G T) :
    ((E).inverse.obj M).fst = M.left := by rfl

@[simp] theorem equivCostructuredArrow_inverse_obj_snd (M : CostructuredArrow G T) :
    ((E).inverse.obj M).snd = P₀ := by rfl

@[simp] theorem equivCostructuredArrow_inverse_obj_iso_hom (M : CostructuredArrow G T) :
    ((E).inverse.obj M).iso.hom =
      eqToHom (congrArg F.obj (equivCostructuredArrow_inverse_obj_fst e t P₀ w h M)) ≫
        e.inv.app M.left ≫ M.hom ≫ t.inv.app P₀ ≫ eqToHom (congrArg p.obj
          (equivCostructuredArrow_inverse_obj_snd e t P₀ w h M).symm) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem equivCostructuredArrow_inverse_obj_iso_inv (M : CostructuredArrow G T) :
    letI := h _ M.hom
    ((E).inverse.obj M).iso.inv =
      eqToHom (congrArg p.obj (equivCostructuredArrow_inverse_obj_snd e t P₀ w h M)) ≫
        t.hom.app P₀ ≫ inv M.hom ≫ e.hom.app M.left ≫ eqToHom (congrArg F.obj
          (equivCostructuredArrow_inverse_obj_fst e t P₀ w h M).symm) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  exact Category.assoc _ _ _

@[simp] theorem equivCostructuredArrow_inverse_map_fst
    {M N : CostructuredArrow G T} (f : M ⟶ N) :
    ((E).inverse.map f).fst =
      eqToHom (equivCostructuredArrow_inverse_obj_fst e t P₀ w h M) ≫ f.left ≫
        eqToHom (equivCostructuredArrow_inverse_obj_fst e t P₀ w h N).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem equivCostructuredArrow_inverse_map_snd
    {M N : CostructuredArrow G T} (f : M ⟶ N) :
    ((E).inverse.map f).snd =
      eqToHom ((equivCostructuredArrow_inverse_obj_snd e t P₀ w h M).trans
        (equivCostructuredArrow_inverse_obj_snd e t P₀ w h N).symm) := by rfl

/-- The second projection of the inverse is constant at the chosen point. -/
@[simp] theorem equivCostructuredArrow_inverse_comp_π₂ :
    (E).inverse ⋙ π₂ F p = (Functor.const _).obj P₀ := by rfl

@[simp] theorem equivCostructuredArrow_unitIso_hom_app_snd (M : CategoricalPullback F p) :
    ((E).unitIso.hom.app M).snd =
      (w M.snd).hom ≫ eqToHom (equivCostructuredArrow_inverse_obj_snd e t P₀ w h
        ((E).functor.obj M)).symm := by
  erw [eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem equivCostructuredArrow_unitIso_inv_app_snd (M : CategoricalPullback F p) :
    ((E).unitIso.inv.app M).snd =
      eqToHom (equivCostructuredArrow_inverse_obj_snd e t P₀ w h
        ((E).functor.obj M)) ≫ (w M.snd).inv := by
  erw [eqToHom_refl, Category.id_comp]
  rfl

/-- Forgetting the arrow recovers the first projection of the pullback. -/
@[simp] theorem equivCostructuredArrow_functor_comp_proj :
    (E).functor ⋙ CostructuredArrow.proj _ _ = π₁ F p := by rfl

/-- The inverse equivalence also commutes strictly with the forgetful functors. -/
@[simp] theorem equivCostructuredArrow_inverse_comp_π₁ :
    (E).inverse ⋙ π₁ F p = CostructuredArrow.proj _ _ := by rfl

@[simp] theorem equivCostructuredArrow_unitIso_hom_app_fst (M : CategoricalPullback F p) :
    ((E).unitIso.hom.app M).fst =
      eqToHom ((equivCostructuredArrow_inverse_obj_fst e t P₀ w h
        ((E).functor.obj M)).trans
          (equivCostructuredArrow_functor_obj_left e t P₀ w h M)).symm := by rfl

@[simp] theorem equivCostructuredArrow_unitIso_inv_app_fst (M : CategoricalPullback F p) :
    ((E).unitIso.inv.app M).fst =
      eqToHom ((equivCostructuredArrow_inverse_obj_fst e t P₀ w h
        ((E).functor.obj M)).trans
          (equivCostructuredArrow_functor_obj_left e t P₀ w h M)) := by rfl

@[simp] theorem equivCostructuredArrow_counitIso_hom_app_left (M : CostructuredArrow G T) :
    ((E).counitIso.hom.app M).left =
      eqToHom ((equivCostructuredArrow_functor_obj_left e t P₀ w h
        ((E).inverse.obj M)).trans
          (equivCostructuredArrow_inverse_obj_fst e t P₀ w h M)) := by rfl

@[simp] theorem equivCostructuredArrow_counitIso_inv_app_left (M : CostructuredArrow G T) :
    ((E).counitIso.inv.app M).left =
      eqToHom ((equivCostructuredArrow_functor_obj_left e t P₀ w h
        ((E).inverse.obj M)).trans
          (equivCostructuredArrow_inverse_obj_fst e t P₀ w h M)).symm := by rfl

end CategoryTheory.Limits.CategoricalPullback
