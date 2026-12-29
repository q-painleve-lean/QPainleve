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

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Limits.CategoricalPullback

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- Forget the unique second component of the pullback, retaining the structural isomorphism
as a morphism to the chosen point. The inverse uses invertibility of all morphisms in `D`. -/
@[simps! functor_obj_left functor_obj_hom functor_map_left
  inverse_obj_fst inverse_obj_snd inverse_obj_iso_hom inverse_map_fst inverse_map_snd
  unitIso_hom_app_fst unitIso_inv_app_fst counitIso_hom_app_left counitIso_inv_app_left]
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

end CategoryTheory.Limits.CategoricalPullback
