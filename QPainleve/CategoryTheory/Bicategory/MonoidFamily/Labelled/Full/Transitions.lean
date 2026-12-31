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

/-- The unit formula also holds with a specified representative of the identity. -/
@[simp↓] theorem labelled_fullsubcategory_mapId'_hom (f : X ⟶ X) (h : f = 𝟙 X) (V : P.Obj X) :
    ((P.fullsubcategory.mapId' f h).hom.toNatTrans.app V).hom.iso.hom.hom =
      (F.mapId' f h).hom.toNatTrans.app V.obj.W.X := by
  subst f
  rw [mapId'_eq_mapId, mapId'_eq_mapId, A.labelled_fullsubcategory_mapId_hom P]

/-- The composite formula also holds with a specified representative of the composite. -/
@[simp↓] theorem labelled_fullsubcategory_mapComp'_hom (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (h : f ≫ g = k) (V : P.Obj X) :
    ((P.fullsubcategory.mapComp' f g k h).hom.toNatTrans.app V).hom.iso.hom.hom =
      (F.mapComp' f g k h).hom.toNatTrans.app V.obj.W.X := by
  subst k
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp, A.labelled_fullsubcategory_mapComp_hom P]

/-- The inverse unit formula also holds with a specified representative of the identity. -/
@[simp↓] theorem labelled_fullsubcategory_mapId'_inv (f : X ⟶ X) (h : f = 𝟙 X) (V : P.Obj X) :
    ((P.fullsubcategory.mapId' f h).inv.toNatTrans.app V).hom.iso.hom.hom =
      (F.mapId' f h).inv.toNatTrans.app V.obj.W.X := by
  subst f
  rw [mapId'_eq_mapId, mapId'_eq_mapId, A.labelled_fullsubcategory_mapId_inv P]

/-- The inverse composite formula also holds with a specified representative of the composite. -/
@[simp↓] theorem labelled_fullsubcategory_mapComp'_inv (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (h : f ≫ g = k) (V : P.Obj X) :
    ((P.fullsubcategory.mapComp' f g k h).inv.toNatTrans.app V).hom.iso.hom.hom =
      (F.mapComp' f g k h).inv.toNatTrans.app V.obj.W.X := by
  subst k
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp, A.labelled_fullsubcategory_mapComp_inv P]

end CategoryTheory.Pseudofunctor.MonoidFamily
