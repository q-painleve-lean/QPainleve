/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Labelled.Tensor.Basic
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Action

/-! # Varying the line in a twist of labelled modules -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod.Labelled
open scoped CategoryTheory.Obj
open TauCeti.AlgebraicGeometry

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory.ObjectProperty

variable {Y : Scheme.{u}} {A : Y.Modules} [MonObj A] {I G : Type*}
    (P : ObjectProperty (Mod.Labelled I G A))
    (h : ∀ (L : InvertibleSheaf Y) M, P M → P ((tensorBy L.obj).obj M))

local notation "𝓛" => Core (InvertibleSheaf Y)

/-- Tensor the labelled module by a varying line, including changes
of the line by arbitrary isomorphisms. -/
def tensorLines : 𝓛 ⥤ P.FullSubcategory ⥤ P.FullSubcategory :=
  letI := Mod.Labelled.tensorAction (I := I) (G := G) (A := A)
  let T := (SheafOfModules.isInvertible Y).ι.core ⋙
    MonoidalRightAction.curriedAction (Core Y.Modules) (Mod.Labelled I G A)
  { obj L := P.lift (P.ι ⋙ tensorBy L.of.obj) (fun M ↦ h L.of _ M.property)
    map g :=
      { app M := ObjectProperty.homMk ((T.map g).app M.obj)
        naturality _ _ a := P.hom_ext ((T.map g).naturality a.hom) }
    map_id L := NatTrans.ext (funext fun M ↦
      P.hom_ext (NatTrans.congr_app (T.map_id L) M.obj))
    map_comp g k := NatTrans.ext (funext fun M ↦
      P.hom_ext (NatTrans.congr_app (T.map_comp g k) M.obj)) }

local notation "T" => tensorLines P h

/-- Forgetting the property turns the uncurried line action into the ambient action. -/
theorem tensorLines_uncurry_comp_ι :
    letI := Mod.Labelled.tensorAction (I := I) (G := G) (A := A)
    Functor.uncurry.obj (T).flip ⋙ P.ι =
      P.ι.prod (𝟭 (Core (InvertibleSheaf Y))) ⋙
        Functor.uncurry.obj ((SheafOfModules.isInvertible Y).ι.core ⋙
          MonoidalRightAction.curriedAction (Core Y.Modules) (Mod.Labelled I G A)).flip := by
  rfl

variable (L : Core (InvertibleSheaf Y))

theorem tensorLines_obj [P.IsClosedUnderIsomorphisms] :
    (T).obj L = (tensorLineEquivalence L.of P (h L.of) (h L.of.dual)).functor := by
  exact CategoryTheory.Functor.ext (fun M ↦ ObjectProperty.FullSubcategory.ext
    (tensorLineEquivalence_obj L.of P (h L.of) (h L.of.dual) M).symm)

theorem tensorLines_obj_dual [P.IsClosedUnderIsomorphisms] :
    (tensorLineEquivalence L.of P (h L.of) (h L.of.dual)).inverse =
      (T).obj (Core.mk L.of.dual) :=
  CategoryTheory.Functor.ext (fun M ↦ ObjectProperty.FullSubcategory.ext
    (tensorLineEquivalence_inverse_obj L.of P (h L.of) (h L.of.dual) M))

/-- Twisting by a line and then by its dual recovers the labelled module naturally. -/
def tensorLinesUnitIso [P.IsClosedUnderIsomorphisms] :
    𝟭 P.FullSubcategory ≅ (T).obj L ⋙ (T).obj (Core.mk L.of.dual) :=
  (tensorLineEquivalence L.of P (h L.of) (h L.of.dual)).unitIso ≪≫
    eqToIso (by rw [tensorLines_obj_dual, tensorLines_obj P h L])

section

variable [P.IsClosedUnderIsomorphisms] (M : P.FullSubcategory)

local notation "E" => tensorLineEquivalence L.of P (h L.of) (h L.of.dual)

@[simp] theorem tensorLinesUnitIso_hom_app_hom :
    ((tensorLinesUnitIso P h L).hom.app M).hom =
      ((E).unitIso.hom.app M).hom ≫
        eqToHom (by rw [tensorLines_obj_dual, tensorLines_obj P h L]) := by
  simp only [tensorLinesUnitIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom]

@[simp] theorem tensorLinesUnitIso_inv_app_hom :
    ((tensorLinesUnitIso P h L).inv.app M).hom =
      eqToHom (by rw [tensorLines_obj_dual, tensorLines_obj P h L]) ≫
        ((E).unitIso.inv.app M).hom := by
  simp only [tensorLinesUnitIso, Iso.trans_inv, NatTrans.comp_app, eqToIso.inv, eqToHom_app,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom]

end

instance [P.IsClosedUnderIsomorphisms] : ((T).obj L).IsEquivalence := by
  rw [tensorLines_obj]
  infer_instance

@[simp] theorem tensorLines_obj_obj (M : P.FullSubcategory) :
    (((T).obj L).obj M).obj = (tensorBy L.of.obj).obj M.obj := by rfl

@[simp] theorem tensorLines_obj_map {M N : P.FullSubcategory} (a : M ⟶ N) :
    (((T).obj L).map a).hom =
      eqToHom (tensorLines_obj_obj P h L M) ≫ (tensorBy L.of.obj).map a.hom ≫
        eqToHom (tensorLines_obj_obj P h L N).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem tensorLines_map_app {K L : Core (InvertibleSheaf Y)} (g : K ⟶ L)
    (M : P.FullSubcategory) :
    (((T).map g).app M).hom =
      eqToHom (tensorLines_obj_obj P h K M) ≫
        (tensorByIso ((SheafOfModules.isInvertible Y).ι.mapIso g.iso)).hom.app M.obj ≫
        eqToHom (tensorLines_obj_obj P h L M).symm := by
  erw [eqToHom_refl, Category.id_comp,
    eqToHom_refl, Category.comp_id]
  rfl

end CategoryTheory.ObjectProperty
