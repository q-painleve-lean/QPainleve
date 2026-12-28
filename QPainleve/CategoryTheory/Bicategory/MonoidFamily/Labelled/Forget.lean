/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Pseudofunctor

/-!
# Forgetting labelled subobjects

The projection to modules is a strong transformation. The comparison
isomorphisms are identity maps on the modules.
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
    (A : MonoidFamily F) (I : Type w) (G : Type w') {X Y : LocallyDiscrete B}

/-- Forget the labelled steps, keeping the whole action. -/
@[expose] def forgetLabels : A.labelled I G ⟶ A.modules :=
  StrongTrans.ofComponents (F := A.labelled I G) (H := A.modules)
    (fun _ ↦ Labelled.forget) (fun _ ↦ Iso.refl _)
    (fun _ M ↦ (Category.id_comp _).trans
      (congrArg Iso.hom (A.labelled_mapId_hom_app_iso M)).symm)
    (fun f g M ↦ Category.comp_eq_comp_comp_of_eq_id rfl rfl
      ((A.modules.map g).toFunctor.map_id _)
      (congrArg Iso.hom (A.labelled_mapComp_hom_app_iso f g M)))

@[simp] theorem forgetLabels_app_toFunctor (X : LocallyDiscrete B) :
    ((forgetLabels.{u,v,w,w'} A I G).app X).toFunctor =
      Labelled.forget (B := (A.obj X).X) (I := I) (G := G) := by rfl

@[simp] theorem forgetLabels_naturality_hom_app (f : X ⟶ Y)
    (M : Labelled I G (A.obj X).X) :
    ((forgetLabels.{u,v,w,w'} A I G).naturality f).hom.toNatTrans.app M = eqToHom (by
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor, forgetLabels_app_toFunctor.{u,v,w,w'},
        forgetLabels_app_toFunctor.{u,v,w,w'}]
      rfl) := by
  unfold forgetLabels
  rfl

@[simp] theorem forgetLabels_naturality_inv_app (f : X ⟶ Y)
    (M : Labelled I G (A.obj X).X) :
    ((forgetLabels.{u,v,w,w'} A I G).naturality f).inv.toNatTrans.app M = eqToHom (by
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor, forgetLabels_app_toFunctor.{u,v,w,w'},
        forgetLabels_app_toFunctor.{u,v,w,w'}]
      rfl) := by
  unfold forgetLabels
  rfl

end CategoryTheory.Pseudofunctor.MonoidFamily
