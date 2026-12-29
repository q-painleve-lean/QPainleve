/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Diagram.LineFrame
public import QPainleve.AlgebraicGeometry.Modules.Labelled.Tensor.Subfamily
public import QPainleve.AlgebraicGeometry.Modules.Labelled.Window.Frame
import QPainleve.CategoryTheory.Comma.StructuredArrow

/-! # The relative frame equivalence for a line-valued window -/

public noncomputable section

open CategoryTheory Bicategory MonoidalCategory Mod.Labelled Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules.Filtration Pseudofunctor
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe v w

namespace CategoryTheory.Pseudofunctor.ObjectProperty

variable {J : Type*} [Category* J] {X : J ⥤ Scheme.{max v w}}
    {A : MonoidFamily (overDiagram X)} {I : Type v} {G : Type w}
    (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]
    (h : ∀ (i : J) (L : InvertibleSheaf (X.obj i))
      (M : Mod.Labelled I G (algebraAt A i).X), labelledPropertyAt P i M →
        labelledPropertyAt P i ((tensorBy L.obj).obj M))
    (L : P.fullsubcategory ⟶ (linesOn X).fullsubcategory.core)
    {R B : Type*} (σ : R → B → I × G) (t : R → B)
    (hw : ∀ i : J, ∀ M : (labelledPropertyAt P i).FullSubcategory,
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (X.obj i)
        ((windowFunctor t).obj ((Mod.Labelled.select σ).obj M.obj)))
    (e : ∀ i : J, (L.app ⟨op i⟩).toFunctor ≅ (labelledPropertyAt P i).windowLine σ t (hw i))
    [P.IsClosedUnderIsomorphisms]

local notation "𝓛" => Pseudofunctor.core (Pseudofunctor.ObjectProperty.fullsubcategory (linesOn X))

/-- The window trivialization and an arbitrary line reconstruct the full family. -/
def windowFrameSplitting :
    Bicategory.Equivalence (pointwiseProd (lineFrames L) (𝓛)) P.fullsubcategory := by
  refine TauCeti.Stack.frames.equivalence.{max v w + 1, max v w} L (unitLine X)
      (P.tensorLines h) ?_
  rintro ⟨⟨i⟩⟩
  rw [tensorLines_app_toFunctor]
  have : (labelledPropertyAt P i).IsClosedUnderIsomorphisms :=
    inferInstanceAs ((P.prop ⟨op i⟩).IsClosedUnderIsomorphisms)
  have H := (CategoryTheory.ObjectProperty.windowFrameEquivalence (labelledPropertyAt P i)
    (h i) σ t (hw i)).isEquivalence_functor
  rw [CategoryTheory.ObjectProperty.windowFrameEquivalence_functor,
    CategoryTheory.Functor.tensorAction_def] at H
  apply CostructuredArrow.isEquivalence_proj_prod_comp_of_iso (e i)
  exact H

local notation "E" => windowFrameSplitting P h L σ t hw e

/-- The forward transformation forgets the frame and tensors with the supplied line. -/
@[simp] theorem windowFrameSplitting_hom :
    (E).hom = TauCeti.Stack.frames.act.{max v w + 1, max v w} L (unitLine X)
      (P.tensorLines h) := by
  unfold windowFrameSplitting
  exact TauCeti.Stack.frames.equivalence_hom _ _ _ _

/-- Recover the underlying labelled object by tensoring on the right. -/
@[simp↓] theorem windowFrameSplitting_hom_obj (i : J)
    (M : (lineFrames L).obj ⟨op i⟩) (K : Core (InvertibleSheaf (X.obj i))) :
    (((E).hom.app ⟨op i⟩).toFunctor.obj (M, K)).obj =
      (tensorBy (A := (algebraAt A i).X) K.of.obj).obj M.fst.obj := by
  rw [windowFrameSplitting_hom, TauCeti.Stack.frames.act_app_toFunctor, Functor.comp_obj]
  exact tensorLines_app_obj_obj P h i (M.fst, K)

end CategoryTheory.Pseudofunctor.ObjectProperty
