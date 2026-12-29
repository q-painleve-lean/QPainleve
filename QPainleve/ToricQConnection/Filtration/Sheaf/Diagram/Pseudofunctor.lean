/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Transitions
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

/-- Filtered modules at one vertex of the diagram. -/
abbrev Fibre (X : C) :=
  Filtered (A := (algebraAt A X).X) (E.j X) w (E.q X) (E.sectionMap X) d e

local notation "F" => E.Fibre w d e

instance : (E.property w d e).IsClosedUnderMapObj where
  map_obj {X Y M} hM f := by
    let V : F X.as.unop := ⟨M, hM⟩
    let g := f.as.unop
    let W := (Filtered.baseChange (S.map g) (algebraAtMap A g).hom (E.transition g)
      (E.transition_map g) (E.map_q g) (E.map_section g)).obj V
    have h : (A.labelledMap I ℤ f).obj M = W.obj := by
      rw [Pseudofunctor.MonoidFamily.labelledMap_eq]
      rfl
    exact h.symm ▸ W.property

/-- Reindex filtered modules by restricting the transition of labelled modules. -/
abbrev baseChange (f : X ⟶ Y) : F Y ⥤ F X :=
  windowTransition (E.property w d e) f

/-- The diagram transition is filtered base change on a single arrow. -/
theorem baseChange_eq (f : X ⟶ Y) :
    E.baseChange w d e f =
      Filtered.baseChange (w := w) (d := d) (e := e) (S.map f) (algebraAtMap A f).hom
        (E.transition f) (E.transition_map f) (E.map_q f) (E.map_section f) := by rfl

/-- The filtered groupoids form a full subpseudofunctor, retaining all
isomorphisms which carry each step onto its counterpart. -/
@[expose] def filtered := (E.property w d e).fullsubcategory

instance (X : LocallyDiscrete Cᵒᵖ) : IsGroupoid ((E.filtered w d e).obj X) :=
  inferInstanceAs (IsGroupoid (E.Fibre w d e X.as.unop))

end Diagram

end AlgebraicGeometry.Scheme.Modules.Filtration
