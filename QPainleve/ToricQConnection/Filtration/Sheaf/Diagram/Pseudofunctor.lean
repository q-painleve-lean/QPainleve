/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Basic
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The pseudofunctor of filtered modules over a diagram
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

/-- Filtered modules presented by the filtration data at a single vertex. -/
abbrev concreteFibre (X : C) :=
  Filtered (A := (algebraAt A X).X) (E.j X) w (E.q X) (E.sectionMap X) d e

/-- Base change on the concrete fibres, used to prove closure under reindexing. -/
abbrev concreteBaseChange (f : X ⟶ Y) : E.concreteFibre w d e Y ⥤
    E.concreteFibre w d e X :=
  Filtered.baseChange (S.map f) (algebraAtMap A f).hom (E.transition f)
    (E.transition_map f) (E.map_q f) (E.map_section f)

/-- Reindexing before imposing the conditions gives the underlying labelled object
of the filtered base change. -/
theorem obj_eq (f : X ⟶ Y) (M : E.concreteFibre w d e Y) :
    (A.labelledMap I ℤ f.op.toLoc).obj M.obj = ((E.concreteBaseChange w d e f).obj M).obj := by
  rw [Pseudofunctor.MonoidFamily.labelledMap_eq]
  rfl

instance : (E.property w d e).IsClosedUnderMapObj where
  map_obj {X Y M} hM f := by
    let V : E.concreteFibre w d e X.as.unop := ⟨M, hM⟩
    exact (E.obj_eq w d e f.as.unop V).symm ▸
      ((E.concreteBaseChange w d e f.as.unop).obj V).property

/-- Filtered modules at one vertex of the diagram. -/
abbrev Fibre (X : C) :=
  (E.property w d e).Obj (O X)

/-- Reindex filtered modules by restricting the transition of labelled modules. -/
abbrev baseChange (f : X ⟶ Y) : E.Fibre w d e Y ⥤ E.Fibre w d e X :=
  (E.property w d e).map f.op.toLoc

/-- For computations on a single arrow, the diagram transition agrees with concrete
base change of filtered modules. -/
theorem baseChange_eq_concreteBaseChange (f : X ⟶ Y) :
    E.baseChange w d e f = E.concreteBaseChange w d e f := by rfl

/-- The filtered groupoids form a full subpseudofunctor, retaining all
isomorphisms which carry each step onto its counterpart. -/
@[expose] def filtered := (E.property w d e).fullsubcategory

instance (X : LocallyDiscrete Cᵒᵖ) : IsGroupoid ((E.filtered w d e).obj X) :=
  inferInstanceAs (IsGroupoid (E.Fibre w d e X.as.unop))

end Diagram

end AlgebraicGeometry.Scheme.Modules.Filtration
