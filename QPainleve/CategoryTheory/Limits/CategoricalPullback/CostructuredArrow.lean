/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Fibres of functors to groupoids

For a functor to a groupoid, the categorical pullback along a point is equivalent to the
category of costructured arrows at that point. The point can have any thin category with a
unique object as its domain.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Limits.CategoricalPullback

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- Forget the unique second component of the pullback, retaining the structural isomorphism
as a morphism to the chosen point. The inverse uses invertibility of all morphisms in `D`. -/
noncomputable def equivCostructuredArrow (F : C ⥤ D) {P : Type u₃}
    [Category.{v₃} P] [Unique P] [Quiver.IsThin P] [IsGroupoid D] (p : P ⥤ D) :
    CategoricalPullback F p ≌ CostructuredArrow F (p.obj default) where
  functor :=
    { obj x := CostructuredArrow.mk (x.iso.hom ≫ p.map (eqToHom (Subsingleton.elim _ _)))
      map {X Y} f := CostructuredArrow.homMk f.fst (by
        erw [← Category.assoc, f.w, Category.assoc, ← p.map_comp]
        congr 2
        exact Subsingleton.elim _ _)
      map_id _ := CostructuredArrow.hom_ext _ _ rfl
      map_comp _ _ := CostructuredArrow.hom_ext _ _ rfl }
  inverse :=
    { obj x := ⟨x.left, default, asIso x.hom⟩
      map f := ⟨f.left, 𝟙 _, by rw [p.map_id, Category.comp_id]; exact CostructuredArrow.w f⟩
      map_id _ := hom_ext rfl (Subsingleton.elim _ _)
      map_comp _ _ := hom_ext rfl (Subsingleton.elim _ _) }
  unitIso := NatIso.ofComponents
    (fun x ↦ mkIso (Iso.refl _) (eqToIso (Subsingleton.elim _ _)) (by
      rw [Iso.refl_hom, Functor.map_id, Category.id_comp]
      rfl))
    (fun _ ↦ hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Subsingleton.elim _ _))
  counitIso := NatIso.ofComponents (fun x ↦ CostructuredArrow.isoMk (Iso.refl _) (by
      rw [Iso.refl_hom, Functor.map_id, Category.id_comp]
      change x.hom = x.hom ≫ p.map (eqToHom (Subsingleton.elim default default))
      rw [eqToHom_refl, p.map_id, Category.comp_id]))
    (fun _ ↦ CostructuredArrow.hom_ext _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  functor_unitIso_comp _ := CostructuredArrow.hom_ext _ _ (Category.id_comp _)

variable (F : C ⥤ D) {P : Type u₃} [Category.{v₃} P] [Unique P] [Quiver.IsThin P]
    [IsGroupoid D] (p : P ⥤ D)

@[simp] theorem equivCostructuredArrow_functor_obj_left (M : CategoricalPullback F p) :
    ((equivCostructuredArrow F p).functor.obj M).left = M.fst := by rfl

@[simp] theorem equivCostructuredArrow_functor_obj_hom (M : CategoricalPullback F p) :
    ((equivCostructuredArrow F p).functor.obj M).hom =
      eqToHom (congrArg F.obj (equivCostructuredArrow_functor_obj_left F p M)) ≫
        M.iso.hom ≫ p.map (eqToHom (Subsingleton.elim _ default)) := by
  erw [eqToHom_refl, Category.id_comp]
  rfl

@[simp] theorem equivCostructuredArrow_functor_map_left
    {M N : CategoricalPullback F p} (f : M ⟶ N) :
    ((equivCostructuredArrow F p).functor.map f).left =
      eqToHom (equivCostructuredArrow_functor_obj_left F p M) ≫ f.fst ≫
        eqToHom (equivCostructuredArrow_functor_obj_left F p N).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem equivCostructuredArrow_inverse_obj_fst (M : CostructuredArrow F (p.obj default)) :
    ((equivCostructuredArrow F p).inverse.obj M).fst = M.left := by rfl

@[simp] theorem equivCostructuredArrow_inverse_obj_snd (M : CostructuredArrow F (p.obj default)) :
    ((equivCostructuredArrow F p).inverse.obj M).snd = default := by rfl

@[simp] theorem equivCostructuredArrow_inverse_obj_iso_hom
    (M : CostructuredArrow F (p.obj default)) :
    ((equivCostructuredArrow F p).inverse.obj M).iso.hom =
      eqToHom (congrArg F.obj (equivCostructuredArrow_inverse_obj_fst F p M)) ≫
        M.hom ≫ eqToHom (congrArg p.obj
          (equivCostructuredArrow_inverse_obj_snd F p M).symm) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem equivCostructuredArrow_inverse_map_fst
    {M N : CostructuredArrow F (p.obj default)} (f : M ⟶ N) :
    ((equivCostructuredArrow F p).inverse.map f).fst =
      eqToHom (equivCostructuredArrow_inverse_obj_fst F p M) ≫ f.left ≫
        eqToHom (equivCostructuredArrow_inverse_obj_fst F p N).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

/-- Forgetting the arrow recovers the first projection of the pullback. -/
@[simp] theorem equivCostructuredArrow_comp_proj :
    (equivCostructuredArrow F p).functor ⋙ CostructuredArrow.proj _ _ = π₁ F p := by rfl

end CategoryTheory.Limits.CategoricalPullback
