/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Labelled.Tensor.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Core

/-! # Varying the line in a twist of labelled modules -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod.Labelled
open scoped CategoryTheory.Obj
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {A : Y.Modules} [MonObj A] {I G : Type*}
    (P : ObjectProperty (Mod.Labelled I G A))
    (h : ∀ (L : InvertibleSheaf Y) M, P M → P ((tensorBy L.obj).obj M))

local notation "𝓛" => Core (InvertibleSheaf Y)

/-- Tensor the labelled module by a varying line, including changes
of the line by arbitrary isomorphisms. -/
@[expose] def tensorLines : 𝓛 ⥤ P.FullSubcategory ⥤ P.FullSubcategory where
  obj L := P.lift (P.ι ⋙ tensorBy L.of.obj) (fun M ↦ h L.of _ M.property)
  map g :=
    { app M := ObjectProperty.homMk
        ((tensorByIso ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y).ι.mapIso
          g.iso)).hom.app M.obj)
      naturality _ _ a := P.hom_ext ((tensorByIso _).hom.naturality a.hom) }
  map_id L := by
    apply NatTrans.ext
    funext M
    apply P.hom_ext
    apply Mod.Labelled.hom_ext
    simp only [ObjectProperty.homMk_hom, tensorByIso_hom_app_iso]
    apply Iso.ext
    exact M.obj.W.tensorLeft.map_id L.of.obj
  map_comp g k := by
    apply NatTrans.ext
    funext M
    apply P.hom_ext
    apply Mod.Labelled.hom_ext
    simp only [NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      comp_iso, tensorByIso_hom_app_iso]
    apply Iso.ext
    exact M.obj.W.tensorLeft.map_comp g.iso.hom.hom k.iso.hom.hom

local notation "T" => tensorLines P h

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
    CategoryTheory.Functor.isoWhiskerLeft _ (eqToIso (tensorLines_obj_dual P h L)) ≪≫
    CategoryTheory.Functor.isoWhiskerRight (eqToIso (tensorLines_obj P h L)).symm _

instance [P.IsClosedUnderIsomorphisms] : ((T).obj L).IsEquivalence := by
  rw [tensorLines_obj]
  infer_instance

@[simp] theorem tensorLines_obj_obj (M : P.FullSubcategory) :
    (((T).obj L).obj M).obj = (tensorBy L.of.obj).obj M.obj := by rfl

@[simp] theorem tensorLines_obj_map {M N : P.FullSubcategory} (a : M ⟶ N) :
    (((T).obj L).map a).hom = (tensorBy L.of.obj).map a.hom := by rfl

@[simp] theorem tensorLines_map_app {K L : Core (InvertibleSheaf Y)} (g : K ⟶ L)
    (M : P.FullSubcategory) :
    (((T).map g).app M).hom =
      (tensorByIso ((SheafOfModules.isInvertible Y).ι.mapIso g.iso)).hom.app M.obj := by rfl

end AlgebraicGeometry.Scheme.Modules
