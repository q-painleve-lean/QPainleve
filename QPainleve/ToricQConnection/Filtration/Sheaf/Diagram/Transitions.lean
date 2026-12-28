/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Pseudofunctor

/-!
# Pullback on the filtered groupoids

These formulas evaluate the transitions and both coherence isomorphisms
on each underlying module and its labelled subobjects.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans
open CategoryTheory.Functor.LaxMonoidal

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    (A : Pseudofunctor.MonoidFamily (overDiagram S)) {I D : Type*} {X Y : C}

local notation "O" X:arg => LocallyDiscrete.mk (op X)

namespace Diagram

variable {A} (E : Diagram A I D) (w : D → I → ℤ) [Fintype I] (d : I → ℤ) (e : ℤ)

local notation "F" => E.Fibre w d e
local notation "P" => E.filtered w d e

/-- The diagram has the prescribed filtered module groupoid at each vertex. -/
@[simp] theorem filtered_obj (X : C) : (P).obj (O X) = Cat.of (F X) := by rfl

/-- Reindexing filtered modules agrees naturally with filtered base change. -/
def filteredMapIso (f : X ⟶ Y) :
    ((P).map f.op.toLoc).toFunctor ≅ E.baseChange w d e f :=
  Iso.refl _

@[simp] theorem filteredMapIso_hom_app (f : X ⟶ Y) (M : F Y) :
    ((E.filteredMapIso w d e f).hom.app M).hom.iso.hom.hom =
      𝟙 ((pullback (S.map f)).obj M.obj.W.X) := by rfl

@[simp] theorem filteredMapIso_inv_app (f : X ⟶ Y) (M : F Y) :
    ((E.filteredMapIso w d e f).inv.app M).hom.iso.hom.hom =
      𝟙 ((pullback (S.map f)).obj M.obj.W.X) := by rfl

/-- The transition functor takes the same objects as filtered base change. -/
theorem filtered_map_obj (f : X ⟶ Y) (M : F Y) :
    ((P).map f.op.toLoc).toFunctor.obj M = (E.baseChange w d e f).obj M := by
  apply ObjectProperty.FullSubcategory.ext
  exact E.obj_eq w d e f M

@[simp] theorem filtered_map_module (f : X ⟶ Y) (M : F Y) :
    (((P).map f.op.toLoc).toFunctor.obj M).obj.W = (A.reindex f.op.toLoc).obj M.obj.W := by rfl

@[simp] theorem filtered_map_step (f : X ⟶ Y) (M : F Y) (i : I) (n : ℤ) :
    (((P).map f.op.toLoc).toFunctor.obj M).obj.step i n =
      pulled (S.map f) (M.obj.step i n) :=
  (pulled_eq_imageSubobject (S.map f) (M.obj.step i n)).symm

@[simp] theorem filtered_map_hom (f : X ⟶ Y) {M N : F Y} (a : M ⟶ N) :
    (((P).map f.op.toLoc).toFunctor.map a).hom.iso.hom.hom =
      (pullback (S.map f)).map a.hom.iso.hom.hom := by rfl

/-- The identity comparison is induced by the comparison on sheaves. -/
@[simp] theorem filtered_mapId_hom (M : F X) :
    (((P).mapId (O X)).hom.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapId (O X)).hom.toNatTrans.app M.obj.W.X := by
  have h := (A.labelled_mapId_hom_app_iso (X := O X) M.obj)
  exact (congrArg (fun t ↦ t.hom.hom) h).trans (A.modules_mapId_hom_app_hom (X := O X) M.obj.W)

variable {Z : C}

/-- Composition is computed by the comparison on sheaves. -/
@[simp] theorem filtered_mapComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) (M : F Z) :
    (((P).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M.obj.W.X := by
  have h := A.labelled_mapComp_hom_app_iso g.op.toLoc f.op.toLoc M.obj
  exact (congrArg (fun t ↦ t.hom.hom) h).trans
    (A.modules_mapComp_hom_app_hom g.op.toLoc f.op.toLoc M.obj.W)

/-- The inverse identity comparison is induced by the comparison on sheaves. -/
@[simp] theorem filtered_mapId_inv (M : F X) :
    (((P).mapId (O X)).inv.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapId (O X)).inv.toNatTrans.app M.obj.W.X := by
  have h := (A.labelled_mapId_inv_app_iso (X := O X) M.obj)
  exact (congrArg (fun t ↦ t.hom.hom) h).trans (A.modules_mapId_inv_app_hom (X := O X) M.obj.W)

/-- Inverse composition is computed by the comparison on sheaves. -/
@[simp] theorem filtered_mapComp_inv (f : X ⟶ Y) (g : Y ⟶ Z) (M : F Z) :
    (((P).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app M.obj.W.X := by
  have h := A.labelled_mapComp_inv_app_iso g.op.toLoc f.op.toLoc M.obj
  exact (congrArg (fun t ↦ t.hom.hom) h).trans
    (A.modules_mapComp_inv_app_hom g.op.toLoc f.op.toLoc M.obj.W)

end Diagram

end AlgebraicGeometry.Scheme.Modules.Filtration
