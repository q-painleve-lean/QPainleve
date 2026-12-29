/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Pseudofunctor
import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Full.Transitions
import TauCeti.CategoryTheory.Endomorphism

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

/-- Reindexing filtered modules is the filtered base change functor. -/
@[simp] theorem filtered_map_toFunctor (f : X ⟶ Y) :
    ((P).map f.op.toLoc).toFunctor = E.baseChange w d e f := by rfl

/-- The module action is obtained by reindexing along the algebra family. -/
@[simp↓] theorem baseChange_module (f : X ⟶ Y) (M : F Y) :
    ((E.baseChange w d e f).obj M).obj.W = (A.reindex f.op.toLoc).obj M.obj.W := by
  exact A.labelledMap_obj_W f.op.toLoc M.obj

/-- Each step after base change is the image of the pullback of that step. -/
@[simp] theorem baseChange_step (f : X ⟶ Y) (M : F Y) (i : I) (n : ℤ) :
    ((E.baseChange w d e f).obj M).obj.step i n = pulled (S.map f) (M.obj.step i n) := by
  exact Filtered.baseChange_step (w := w) (d := d) (e := e) (S.map f) (algebraAtMap A f).hom
    (E.transition f) (E.transition_map f) (E.map_q f) (E.map_section f) M i n

/-- Scalar automorphisms pull back along the map on global units. -/
@[simp] theorem mapAut_labelledScalars (f : X ⟶ Y) (V : F Y)
    (u : Γ(S.obj Y, ⊤)ˣ) :
    (E.baseChange w d e f).mapAut V (labelledScalars _ V u) =
      labelledScalars _ ((E.baseChange w d e f).obj V)
        (Units.map (S.map f).appTop.hom.toMonoidHom u) := by
  apply Functor.mapAut_injective (Filtered.underlying : F X ⥤ (S.obj X).Modules) _
  apply Aut.ext
  apply Iso.ext
  rw [Functor.mapAut_apply_asIso, Functor.mapIso_hom]
  exact (mapLabelled_scalar (S.map f) (algebraAtMap A f).hom V u).trans
    (labelledScalars_hom _ ((E.baseChange w d e f).obj V)
        (Units.map (S.map f).appTop.hom.toMonoidHom u)).symm

/-- The identity comparison is induced by the comparison on sheaves. -/
@[simp] theorem filtered_mapId_hom (M : F X) :
    (((P).mapId (O X)).hom.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapId (O X)).hom.toNatTrans.app M.obj.W.X := by
  exact A.labelled_fullsubcategory_mapId_hom (E.property w d e) (X := O X) M

variable {Z : C}

/-- Composition is computed by the comparison on sheaves. -/
@[simp] theorem filtered_mapComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) (M : F Z) :
    (((P).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M.obj.W.X := by
  exact A.labelled_fullsubcategory_mapComp_hom (E.property w d e) g.op.toLoc f.op.toLoc M

/-- The inverse identity comparison is induced by the comparison on sheaves. -/
@[simp] theorem filtered_mapId_inv (M : F X) :
    (((P).mapId (O X)).inv.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapId (O X)).inv.toNatTrans.app M.obj.W.X := by
  exact A.labelled_fullsubcategory_mapId_inv (E.property w d e) (X := O X) M

/-- Inverse composition is computed by the comparison on sheaves. -/
@[simp] theorem filtered_mapComp_inv (f : X ⟶ Y) (g : Y ⟶ Z) (M : F Z) :
    (((P).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app M.obj.W.X := by
  exact A.labelled_fullsubcategory_mapComp_inv (E.property w d e) g.op.toLoc f.op.toLoc M

end Diagram

end AlgebraicGeometry.Scheme.Modules.Filtration
