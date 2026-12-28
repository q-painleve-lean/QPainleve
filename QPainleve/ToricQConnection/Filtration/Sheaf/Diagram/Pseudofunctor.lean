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

variable {A} (E : Diagram A I D)

/-- A chosen surjective comparison of the generators along a base map. -/
def transition (f : X ⟶ Y) (m : D) : E.L X m ⟶ (pullback (S.map f)).obj (E.L Y m) :=
  (E.exists_transition f m).choose

instance (f : X ⟶ Y) (m : D) : Epi (E.transition f m) :=
  (E.exists_transition f m).choose_spec.1

/-- The transition respects the generator maps to the algebra. -/
@[reassoc] theorem transition_map (f : X ⟶ Y) (m : D) :
    E.j X m ≫ (algebraAtMap A f).hom = E.transition f m ≫ (pullback (S.map f)).map (E.j Y m) :=
  (E.exists_transition f m).choose_spec.2

/-- The comparison of algebras along a diagram arrow preserves the monoid structure. -/
instance algebraAtMap_isMonHom (f : X ⟶ Y) :
    IsMonHom (N := (pullback (S.map f)).obj (algebraAt A Y).X) (algebraAtMap A f).hom :=
  (algebraAtMap A f).isMonHom_hom

variable (w : D → I → ℤ) [Fintype I] (d : I → ℤ) (e : ℤ)

/-- Filtered modules at one vertex of the diagram. -/
abbrev Fibre (X : C) :=
  Filtered (A := (algebraAt A X).X) (E.j X) w (E.q X) (E.sectionMap X) d e

local notation "F" => E.Fibre w d e

/-- The transition functor on each module fibre. -/
abbrev baseChange (f : X ⟶ Y) : F Y ⥤ F X :=
  Filtered.baseChange (S.map f) (algebraAtMap A f).hom (E.transition f)
    (E.transition_map f) (E.map_q f) (E.map_section f)

/-- Reindexing before imposing the conditions gives the underlying labelled object
of the filtered base change. -/
theorem obj_eq (f : X ⟶ Y) (M : F Y) :
    (A.labelledMap I ℤ f.op.toLoc).obj M.obj = ((E.baseChange w d e f).obj M).obj := by
  rw [Pseudofunctor.MonoidFamily.labelledMap_eq]
  rfl

instance : (E.property w d e).IsClosedUnderMapObj where
  map_obj {X Y M} hM f := by
    let V : F X.as.unop := ⟨M, hM⟩
    exact (E.obj_eq w d e f.as.unop V).symm ▸ ((E.baseChange w d e f.as.unop).obj V).property

/-- The filtered groupoids form a full subpseudofunctor, retaining all
isomorphisms which carry each step onto its counterpart. -/
@[expose] def filtered := (E.property w d e).fullsubcategory

instance (X : LocallyDiscrete Cᵒᵖ) : IsGroupoid ((E.filtered w d e).obj X) :=
  inferInstanceAs (IsGroupoid (E.Fibre w d e X.as.unop))

end Diagram

end AlgebraicGeometry.Scheme.Modules.Filtration
