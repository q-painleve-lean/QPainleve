/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.BaseChange
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Basic
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The pseudofunctor of ordered modules over a diagram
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

/-- Ordered modules at one vertex of the diagram. -/
abbrev Fibre (X : C) :=
  Ordered (A := (algebraAt A X).X) (E.j X) w (E.sectionMap X) (E.eigenvalue X) d

local notation "F" => E.Fibre w d

/-- The transition functor on each module fibre. -/
abbrev reindex (f : X ⟶ Y) : F Y ⥤ F X :=
  letI : IsMonHom (N := (pullback (S.map f)).obj (algebraAt A Y).X) (algebraAtMap A f).hom :=
    (algebraAtMap A f).isMonHom_hom
  Ordered.baseChange (S.map f) (algebraAtMap A f).hom (E.map_image f) (E.map_ray f)

/-- Reindexing an ordered diagram pulls back each integer step of its filtration. -/
theorem reindex_filtration (f : X ⟶ Y) (M : F Y) (i : I) (r : ℤ) :
    RayDiagram.filtration (A := (algebraAt A X).X) ((E.reindex w d f).obj M).obj i r =
      pulled (S.map f) (RayDiagram.filtration (A := (algebraAt A Y).X) M.obj i r) := by
  let : IsMonHom (N := (pullback (S.map f)).obj (algebraAt A Y).X) (algebraAtMap A f).hom :=
    (algebraAtMap A f).isMonHom_hom
  exact Ordered.baseChange_filtration (S.map f) (algebraAtMap A f).hom
    (E.map_image f) (E.map_ray f) M i r

/-- Reindexing before imposing the conditions gives the underlying labelled object
of the ordered base change. -/
theorem obj_eq (f : X ⟶ Y) (M : F Y) :
    (A.labelledMap (RayIndex n) Unit f.op.toLoc).obj M.obj = ((E.reindex w d f).obj M).obj := by
  rw [Pseudofunctor.MonoidFamily.labelledMap_eq]
  rfl

instance : (E.property w d).IsClosedUnderMapObj where
  map_obj {X Y M} hM f := by
    let V : F X.as.unop := ⟨M, hM⟩
    exact (E.obj_eq w d f.as.unop V).symm ▸ ((E.reindex w d f.as.unop).obj V).property

/-- The ordered groupoids form a full subpseudofunctor, retaining all
isomorphisms which carry each step onto its counterpart. -/
@[expose] def ordered := (E.property w d).fullsubcategory

instance (X : LocallyDiscrete Cᵒᵖ) : IsGroupoid ((E.ordered w d).obj X) :=
  inferInstanceAs (IsGroupoid (E.Fibre w d X.as.unop))

end OrderedDiagram

end AlgebraicGeometry.Scheme.Modules.Filtration
