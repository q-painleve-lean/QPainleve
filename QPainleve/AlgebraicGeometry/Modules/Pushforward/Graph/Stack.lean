/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Stack
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Graph.PointsWithLine
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.Inclusion

/-! # The essential image of graph pushforward is the intrinsic fpqc stack -/

public noncomputable section

open CategoryTheory Pseudofunctor TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S)

local notation "QQ" => Hom.graphLineGroupoids f

open Pseudofunctor.ObjectProperty

/-- Allow the inclusion API to infer pullback stability in the presentation of
the module diagram used by graph pushforward. -/
instance graphLineGroupoids_closedUnderMapObj_overDiagram :
    @Pseudofunctor.ObjectProperty.IsClosedUnderMapObj _ _
    (overDiagram (Over.pullback f ⋙ Over.forget X)).core (QQ) :=
  inferInstanceAs (QQ).IsClosedUnderMapObj

variable [IsSeparated f]

local notation "PP" => StrongTrans.essImageObjectProperty (pointsWithLinePushforward f)

/-- The essential image of graph pushforward is precisely the intrinsic graph condition. -/
theorem graphLineImage_iff (i : LocallyDiscrete (Over S)ᵒᵖ)
    (M : Core (Limits.pullback i.as.unop.hom f).Modules) :
    (PP).prop i M ↔ (QQ).prop i M :=
  (pointsWithLinePushforward_essImage_iff f i M).trans
    (congrFun (f.graphLineGroupoids_prop i) M).symm.to_iff

/-- Identify the two full groupoids of graph sheaves without changing the sheaf
or its isomorphisms. Use the inclusion formulas for maps and naturality, and
`equivalenceOfIff_unit` and `equivalenceOfIff_counit` for the coherence isomorphisms. -/
abbrev graphLineImageEquivalence :
    Bicategory.Equivalence (PP).fullsubcategory (QQ).fullsubcategory :=
  equivalenceOfIff (P := PP) (Q := QQ) (graphLineImage_iff f)

local notation "E" => graphLineImageEquivalence f

theorem graphLineImageEquivalence_hom :
    (E).hom = ιOfLE (P := PP) (Q := QQ) (fun i M ↦ (graphLineImage_iff f i M).mp) :=
  equivalenceOfIff_hom _

theorem graphLineImageEquivalence_inv :
    (E).inv = ιOfLE (F := (overDiagram (Over.pullback f ⋙ Over.forget X)).core)
      (P := QQ) (Q := PP) (fun i M ↦ (graphLineImage_iff f i M).mpr) :=
  equivalenceOfIff_inv _

variable {i : LocallyDiscrete (Over S)ᵒᵖ}

theorem graphLineImageEquivalence_hom_obj (M : (PP).Obj i) :
    (((E).hom.app i).toFunctor.obj M).obj = M.obj := by
  erw [graphLineImageEquivalence_hom, ιOfLE_app_obj]

theorem graphLineImageEquivalence_inv_obj (M : (QQ).Obj i) :
    (((E).inv.app i).toFunctor.obj M).obj = M.obj := by
  erw [graphLineImageEquivalence_inv, ιOfLE_app_obj]

/-- Points with a coefficient line satisfy fpqc descent by comparison
with quasi-coherent graph sheaves. -/
instance pointsWithLine_isStack :
    (pointsWithLine f).IsStack (Scheme.fpqcTopology.over S) := by
  let e := (pointsWithLinePushforward f).essImageEquivalence.trans (E)
  exact (Pseudofunctor.isStack_iff_of_isEquivalence e.hom
    (fun _ ↦ e.isEquivalence_hom_app _)).mpr (f.graphLineGroupoids_isStack)

end AlgebraicGeometry.Scheme.Modules
