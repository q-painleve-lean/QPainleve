/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Pseudofunctor
import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Full.Transitions

/-!
# Pullback on the ordered groupoids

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

namespace OrderedDiagram

variable {A} {n : I → ℕ} (E : OrderedDiagram A n D) (w : D → I → ℤ)
    (d : ∀ i, Fin (n i) → ℕ)

local notation "F" => E.Fibre w d
local notation "P" => E.ordered w d

/-- The diagram has the prescribed ordered module groupoid at each vertex. -/
@[simp] theorem ordered_obj (X : C) : (P).obj (O X) = Cat.of (F X) := by rfl

/-- Reindexing ordered modules is the ordered base change functor. -/
@[simp] theorem ordered_map_toFunctor (f : X ⟶ Y) :
    ((P).map f.op.toLoc).toFunctor = E.reindex w d f := by rfl

/-- The identity comparison is induced by the comparison on sheaves. -/
@[simp] theorem ordered_mapId_hom (M : F X) :
    (((P).mapId (O X)).hom.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapId (O X)).hom.toNatTrans.app M.obj.W.X := by
  exact A.labelled_fullsubcategory_mapId_hom (E.property w d) (X := O X) M

variable {Z : C}

/-- Composition is computed by the comparison on sheaves. -/
@[simp] theorem ordered_mapComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) (M : F Z) :
    (((P).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M.obj.W.X := by
  exact A.labelled_fullsubcategory_mapComp_hom (E.property w d) g.op.toLoc f.op.toLoc M

/-- The inverse identity comparison is induced by the comparison on sheaves. -/
@[simp] theorem ordered_mapId_inv (M : F X) :
    (((P).mapId (O X)).inv.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapId (O X)).inv.toNatTrans.app M.obj.W.X := by
  exact A.labelled_fullsubcategory_mapId_inv (E.property w d) (X := O X) M

/-- Inverse composition is computed by the comparison on sheaves. -/
@[simp] theorem ordered_mapComp_inv (f : X ⟶ Y) (g : Y ⟶ Z) (M : F Z) :
    (((P).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app M.obj.W.X := by
  exact A.labelled_fullsubcategory_mapComp_inv (E.property w d) g.op.toLoc f.op.toLoc M

end OrderedDiagram

end AlgebraicGeometry.Scheme.Modules.Filtration
