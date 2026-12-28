/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.Normalization
import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Full.Transitions

/-!
# Pullback on the stable ordered groupoids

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

variable {A} [Fintype I] {n : I → ℕ} (E : OrderedDiagram A n D) (w : D → I → ℤ)
    (d : ∀ i, Fin (n i) → ℕ)
    [hA : ∀ {X Y : C} (f : X ⟶ Y), Epi (algebraAtMap A f).hom]

local notation "F" => E.StableFibre w d
local notation "P" => E.stable w d

/-- The transition functor on the stable fibres. -/
abbrev stableReindex (f : X ⟶ Y) : F Y ⥤ F X :=
  @StableOrdered.baseChange _ _ I D _ n _ (algebraAt A Y).mon _ (algebraAt A X).mon
    (S.map f) (algebraAtMap A f).hom (algebraAtMap A f).isMonHom_hom (hA f)
    _ _ _ _ w _ _ _ _ d (E.map_image f) (E.map_ray f)

/-- Stable reindexing is pullback of ordered diagrams with the index conditions retained. -/
@[simp] theorem stable_map_toFunctor (f : X ⟶ Y) :
    ((P).map f.op.toLoc).toFunctor = E.stableReindex w d f := by rfl

/-- The identity comparison is induced by the comparison on sheaves. -/
@[simp] theorem stable_mapId_hom (M : F X) :
    (((P).mapId (O X)).hom.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapId (O X)).hom.toNatTrans.app M.obj.W.X := by
  exact A.labelled_fullsubcategory_mapId_hom (E.stableProperty w d) (X := O X) M

variable {Z : C}

/-- Composition is computed by the comparison on sheaves. -/
@[simp] theorem stable_mapComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) (M : F Z) :
    (((P).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M.obj.W.X := by
  exact A.labelled_fullsubcategory_mapComp_hom (E.stableProperty w d) g.op.toLoc f.op.toLoc M

/-- The inverse identity comparison is induced by the comparison on sheaves. -/
@[simp] theorem stable_mapId_inv (M : F X) :
    (((P).mapId (O X)).inv.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapId (O X)).inv.toNatTrans.app M.obj.W.X := by
  exact A.labelled_fullsubcategory_mapId_inv (E.stableProperty w d) (X := O X) M

/-- Inverse composition is computed by the comparison on sheaves. -/
@[simp] theorem stable_mapComp_inv (f : X ⟶ Y) (g : Y ⟶ Z) (M : F Z) :
    (((P).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app M).hom.iso.hom.hom =
      ((overDiagram S).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app M.obj.W.X := by
  exact A.labelled_fullsubcategory_mapComp_inv (E.stableProperty w d) g.op.toLoc f.op.toLoc M

end OrderedDiagram

end AlgebraicGeometry.Scheme.Modules.Filtration
