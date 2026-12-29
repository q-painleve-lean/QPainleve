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
  rw [tensorLines_app_toFunctor, unitLine_app_obj]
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

/-- The line coordinate of the inverse splitting recovers the specified window
naturally on each fibre. -/
def windowFrameSplittingInverseLineIso (i : J) :
    ((E).inv.app ⟨op i⟩).toFunctor ⋙ CategoryTheory.Prod.snd _ _ ≅
      (L.app ⟨op i⟩).toFunctor := by
  have : (labelledPropertyAt P i).IsClosedUnderIsomorphisms :=
    inferInstanceAs ((P.prop ⟨op i⟩).IsClosedUnderIsomorphisms)
  let W := CategoryTheory.ObjectProperty.windowFrameEquivalence (labelledPropertyAt P i)
    (h i) σ t (hw i)
  let F : (labelledPropertyAt P i).FullSubcategory ⥤ Core (InvertibleSheaf (X.obj i)) :=
    (L.app ⟨op i⟩).toFunctor
  let d : Core (InvertibleSheaf (X.obj i)) :=
    ((unitLine X).app ⟨op i⟩).toFunctor.obj default
  let u : d = 𝟙_ (Core (InvertibleSheaf (X.obj i))) := unitLine_app_obj X ⟨op i⟩ default
  let C : (lineFrames L).obj ⟨op i⟩ ⥤
      CategoryTheory.ObjectProperty.WindowFrame (labelledPropertyAt P i) σ t (hw i) :=
    (TauCeti.Stack.frames.fiberEquivalence.{max v w + 1, max v w}
      L (unitLine X) ⟨op i⟩).functor ⋙
      CostructuredArrow.map (S := F) (eqToHom u) ⋙
      (CostructuredArrow.mapNatIso (T := 𝟙_ (Core (InvertibleSheaf (X.obj i))))
        (show F ≅ (labelledPropertyAt P i).windowLine σ t (hw i) from e i)).functor
  let D := C.prod (𝟭 (Core (InvertibleSheaf (X.obj i))))
  have hD : ((E).hom.app ⟨op i⟩).toFunctor = D ⋙ W.functor := by
    dsimp only [W]
    rw [windowFrameSplitting_hom, TauCeti.Stack.frames.act_app_toFunctor_eq_comp,
      tensorLines_app_toFunctor, CategoryTheory.ObjectProperty.windowFrameEquivalence_functor,
      CategoryTheory.Functor.tensorAction_def]
    rfl
  refine Iso.inverseCompIso (G := (E).appEquivalence ⟨op i⟩) ?_
  change CategoryTheory.Prod.snd _ _ ≅ ((E).hom.app ⟨op i⟩).toFunctor ⋙ _
  rw [hD]
  exact CategoryTheory.Functor.isoWhiskerLeft D
    (CategoryTheory.ObjectProperty.windowFrameLineIso (labelledPropertyAt P i)
      (h i) σ t (hw i)).symm ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (D ⋙ W.functor) (e i).symm

end CategoryTheory.Pseudofunctor.ObjectProperty
