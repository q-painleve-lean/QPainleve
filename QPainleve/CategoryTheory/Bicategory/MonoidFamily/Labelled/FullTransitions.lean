/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Pseudofunctor

/-!
# Coherence maps on full subpseudofunctors of labelled modules
-/

public noncomputable section

open CategoryTheory Bicategory Limits
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v

namespace CategoryTheory.Pseudofunctor.MonoidFamily

variable {B : Type*} [Category* B] {F : LocallyDiscrete B ⥤ᵖ Cat.{v, u}}
    [∀ X, MonoidalCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.LaxMonoidal]
    [∀ X, Balanced (F.obj X)] [∀ X, HasImages (F.obj X)] [∀ X, HasEqualizers (F.obj X)]
    [F.HasMonoidalComparisons]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.PreservesEpimorphisms]
    (A : MonoidFamily F) {I G : Type*} {X Y Z : LocallyDiscrete B}
    (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]

/-- The identity comparison acts on the ambient object
by the corresponding comparison of the underlying pseudofunctor. -/
@[simp↓] theorem labelled_fullsubcategory_mapId_hom (M : P.Obj X) :
    ((P.fullsubcategory.mapId X).hom.toNatTrans.app M).hom.iso.hom.hom =
      (F.mapId X).hom.toNatTrans.app M.obj.W.X := by
  have h := A.labelled_mapId_hom_app_iso (X := X) M.obj
  exact (congrArg (fun t ↦ t.hom.hom) h).trans (A.modules_mapId_hom_app_hom (X := X) M.obj.W)

/-- The composition comparison acts on the ambient object
by the corresponding comparison of the underlying pseudofunctor. -/
@[simp↓] theorem labelled_fullsubcategory_mapComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) (M : P.Obj X) :
    ((P.fullsubcategory.mapComp f g).hom.toNatTrans.app M).hom.iso.hom.hom =
      (F.mapComp f g).hom.toNatTrans.app M.obj.W.X := by
  have h := A.labelled_mapComp_hom_app_iso f g M.obj
  exact (congrArg (fun t ↦ t.hom.hom) h).trans (A.modules_mapComp_hom_app_hom f g M.obj.W)

/-- The inverse identity comparison acts on the ambient object
by the corresponding comparison of the underlying pseudofunctor. -/
@[simp↓] theorem labelled_fullsubcategory_mapId_inv (M : P.Obj X) :
    ((P.fullsubcategory.mapId X).inv.toNatTrans.app M).hom.iso.hom.hom =
      (F.mapId X).inv.toNatTrans.app M.obj.W.X := by
  have h := A.labelled_mapId_inv_app_iso (X := X) M.obj
  exact (congrArg (fun t ↦ t.hom.hom) h).trans (A.modules_mapId_inv_app_hom (X := X) M.obj.W)

/-- The inverse composition comparison acts on the ambient object
by the corresponding comparison of the underlying pseudofunctor. -/
@[simp↓] theorem labelled_fullsubcategory_mapComp_inv (f : X ⟶ Y) (g : Y ⟶ Z) (M : P.Obj X) :
    ((P.fullsubcategory.mapComp f g).inv.toNatTrans.app M).hom.iso.hom.hom =
      (F.mapComp f g).inv.toNatTrans.app M.obj.W.X := by
  have h := A.labelled_mapComp_inv_app_iso f g M.obj
  exact (congrArg (fun t ↦ t.hom.hom) h).trans (A.modules_mapComp_inv_app_hom f g M.obj.W)

end CategoryTheory.Pseudofunctor.MonoidFamily
