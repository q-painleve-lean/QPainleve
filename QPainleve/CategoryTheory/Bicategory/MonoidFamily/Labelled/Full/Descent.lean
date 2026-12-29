/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Full.Transitions
public import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-! # Forgetting the labels in canonical descent data -/

public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v

namespace CategoryTheory.Pseudofunctor.MonoidFamily

variable {B : Type*} [Category* B] {F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v, u}}
    [∀ X, MonoidalCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.LaxMonoidal]
    [∀ X, Balanced (F.obj X)] [∀ X, HasImages (F.obj X)] [∀ X, HasEqualizers (F.obj X)]
    [F.HasMonoidalComparisons]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.PreservesEpimorphisms]
    {J : Type*} {Y : B} {T : J → B} (f : ∀ i, T i ⟶ Y)
    {A : MonoidFamily F} {I G : Type*}
    (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]

local notation "O" X:arg => LocallyDiscrete.mk (op X)

private theorem canonical_inv {X : B} (r : X ⟶ Y)
    {i : J} (p : X ⟶ T i) (hp : p ≫ f i = r) (M : P.Obj (O Y)) :
    ((P.fullsubcategory.mapComp' (f i).op.toLoc p.op.toLoc r.op.toLoc
      (by subst r; rfl)).inv.toNatTrans.app M).hom.iso.hom.hom =
    (F.mapComp' (f i).op.toLoc p.op.toLoc r.op.toLoc
      (by subst r; rfl)).inv.toNatTrans.app M.obj.W.X := by
  subst r
  erw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  exact A.labelled_fullsubcategory_mapComp_inv P _ _ M

private theorem canonical_hom {X : B} (r : X ⟶ Y)
    {i : J} (p : X ⟶ T i) (hp : p ≫ f i = r) (M : P.Obj (O Y)) :
    ((P.fullsubcategory.mapComp' (f i).op.toLoc p.op.toLoc r.op.toLoc
      (by subst r; rfl)).hom.toNatTrans.app M).hom.iso.hom.hom =
    (F.mapComp' (f i).op.toLoc p.op.toLoc r.op.toLoc
      (by subst r; rfl)).hom.toNatTrans.app M.obj.W.X := by
  subst r
  erw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  exact A.labelled_fullsubcategory_mapComp_hom P _ _ M

/-- The transition of the canonical datum on a labelled module induces
the canonical transition on the underlying object. -/
@[simp↓]
theorem labelled_toDescentData_obj_hom (M : P.Obj (O Y)) {X : B} (r : X ⟶ Y)
    {i j : J} (p : X ⟶ T i) (q : X ⟶ T j) (hp : p ≫ f i = r) (hq' : q ≫ f j = r) :
    (((P.fullsubcategory.toDescentData f).obj M).hom r p q hp hq').hom.iso.hom.hom =
      ((F.toDescentData f).obj M.obj.W.X).hom r p q hp hq' := by
  erw [DescentData.toDescentData_obj_hom, ObjectProperty.FullSubcategory.comp_hom,
    Mod.Labelled.comp_iso, Iso.trans_hom, Mod.comp_hom]
  exact congrArg₂ (· ≫ ·) (canonical_inv f P r p hp M) (canonical_hom f P r q hq' M)

/-- For a lift of the underlying family it suffices to check compatibility
after forgetting all the structure. -/
theorem labelled_nonempty_iso (D : P.fullsubcategory.DescentData f) (M : P.Obj (O Y))
    (t : ∀ i, D.obj i ⟶ ((P.fullsubcategory.toDescentData f).obj M).obj i)
    (comm : ∀ (X : B) (r : X ⟶ Y) (i j : J) (p : X ⟶ T i) (q : X ⟶ T j)
      (hp : p ≫ f i = r) (hq : q ≫ f j = r),
      (F.map p.op.toLoc).toFunctor.map (t i).hom.iso.hom.hom ≫
          ((F.toDescentData f).obj M.obj.W.X).hom r p q hp hq =
        (D.hom r p q hp hq).hom.iso.hom.hom ≫
          (F.map q.op.toLoc).toFunctor.map (t j).hom.iso.hom.hom) :
    Nonempty (D ≅ (P.fullsubcategory.toDescentData f).obj M) := by
  let a (i : J) : (D.obj i : P.Obj (O (T i))) ≅
      (((P.fullsubcategory.toDescentData f).obj M).obj i : P.Obj (O (T i))) :=
    ObjectProperty.isoMk (P.prop (O (T i)))
      ((@Groupoid.isoEquivHom (Mod.Labelled I G (A.obj (O (T i))).X) _ _ _).symm (t i).hom)
  refine ⟨DescentData.isoMk a ?_⟩
  intro X r i j p q hp hq'
  refine ObjectProperty.hom_ext _ (Mod.Labelled.hom_ext (Iso.ext (Mod.hom_ext _ _ ?_)))
  erw [ObjectProperty.FullSubcategory.comp_hom, Mod.Labelled.comp_iso, Iso.trans_hom,
    Mod.comp_hom, labelled_toDescentData_obj_hom]
  exact comm X r i j p q hp hq'

end CategoryTheory.Pseudofunctor.MonoidFamily
