/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Forget
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Projection of a full subpseudofunctor of labelled modules
-/

public noncomputable section

open CategoryTheory Bicategory Limits
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v w w'

namespace CategoryTheory.Pseudofunctor.MonoidFamily

variable {B : Type*} [Category* B] {F : LocallyDiscrete B ⥤ᵖ Cat.{v, max u w w'}}
    [∀ X, MonoidalCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.LaxMonoidal]
    [∀ X, Balanced (F.obj X)] [∀ X, HasImages (F.obj X)] [∀ X, HasEqualizers (F.obj X)]
    [F.HasMonoidalComparisons]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.PreservesEpimorphisms]
    (A : MonoidFamily F) {I : Type w} {G : Type w'} {X Y : LocallyDiscrete B}
    (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]

/-- Restrict the projection to modules to any reindexing-stable property. -/
def forgetLabelsOfProperty : P.fullsubcategory ⟶ A.modules :=
  P.ι ≫ forgetLabels.{u,v,w,w'} A I G

theorem forgetLabelsOfProperty_app_toFunctor (X : LocallyDiscrete B) :
    ((forgetLabelsOfProperty.{u,v,w,w'} A P).app X).toFunctor =
      (P.prop X).ι ⋙ Labelled.forget := by
  erw [forgetLabelsOfProperty, StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
    forgetLabels_app_toFunctor]
  rfl

instance faithful_forgetLabelsOfProperty_app (X : LocallyDiscrete B) :
    ((forgetLabelsOfProperty.{u,v,w,w'} A P).app X).toFunctor.Faithful := by
  rw [forgetLabelsOfProperty_app_toFunctor]
  refine @Functor.Faithful.comp _ _ _ _ _ _ _ _ ?_ ?_
  · exact ObjectProperty.faithful_ι _
  · exact Labelled.instFaithfulForget (I := I) (G := G) (B := (A.obj X).X)

@[simp] theorem forgetLabelsOfProperty_app_obj (M : P.Obj X) :
    ((forgetLabelsOfProperty.{u,v,w,w'} A P).app X).toFunctor.obj M = M.obj.W := by
  rw [forgetLabelsOfProperty_app_toFunctor]
  rfl

@[simp] theorem forgetLabelsOfProperty_app_map {M N : P.Obj X} (a : M ⟶ N) :
    ((forgetLabelsOfProperty.{u,v,w,w'} A P).app X).toFunctor.map a =
      eqToHom (forgetLabelsOfProperty_app_obj.{u,v,w,w'} A P M) ≫ a.hom.iso.hom ≫
        eqToHom (forgetLabelsOfProperty_app_obj.{u,v,w,w'} A P N).symm := by
  exact Functor.congr_hom (forgetLabelsOfProperty_app_toFunctor.{u,v,w,w'} A P X) a

@[simp] theorem forgetLabelsOfProperty_naturality_hom_app (f : X ⟶ Y)
    (M : P.Obj X) :
    (((forgetLabelsOfProperty.{u,v,w,w'} A P).naturality f).hom.toNatTrans.app M).hom =
      eqToHom (by
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor,
          forgetLabelsOfProperty_app_toFunctor.{u,v,w,w'},
          forgetLabelsOfProperty_app_toFunctor.{u,v,w,w'}]
        rfl) := by
  unfold forgetLabelsOfProperty
  erw [StrongTrans.comp_naturality_hom_app]
  erw [forgetLabels_naturality_hom_app.{u,v,w,w'},
    show ((P.ι.naturality f).hom.toNatTrans.app M) = 𝟙 _ from rfl,
    Functor.map_id, Category.id_comp]
  exact eqToHom_map (Mod.forget _) _

@[simp] theorem forgetLabelsOfProperty_naturality_inv_app (f : X ⟶ Y)
    (M : P.Obj X) :
    (((forgetLabelsOfProperty.{u,v,w,w'} A P).naturality f).inv.toNatTrans.app M).hom =
      eqToHom (by
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor,
          forgetLabelsOfProperty_app_toFunctor.{u,v,w,w'},
          forgetLabelsOfProperty_app_toFunctor.{u,v,w,w'}]
        rfl) := by
  unfold forgetLabelsOfProperty
  erw [StrongTrans.comp_naturality_inv_app]
  erw [forgetLabels_naturality_inv_app.{u,v,w,w'},
    show ((P.ι.naturality f).inv.toNatTrans.app M) = 𝟙 _ from rfl,
    Functor.map_id, Category.comp_id]
  exact eqToHom_map (Mod.forget _) _

end CategoryTheory.Pseudofunctor.MonoidFamily
