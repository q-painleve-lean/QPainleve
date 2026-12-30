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

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]

local notation "PP" => StrongTrans.essImageObjectProperty (pointsWithLinePushforward f)
local notation "QQ" => Hom.graphLineGroupoids f

/-- Identify the two full groupoids of graph sheaves without changing the sheaf
or its isomorphisms. This comparison is independent of any choice of coefficient line. -/
def graphLineImageEquivalence :
    Bicategory.Equivalence (PP).fullsubcategory (QQ).fullsubcategory :=
  @Pseudofunctor.ObjectProperty.equivalenceOfIff _ _ _ (PP) (QQ) inferInstance
    (inferInstanceAs (QQ).IsClosedUnderMapObj) fun i M ↦ by
    exact (pointsWithLinePushforward_essImage_iff f i M).trans
      (congrFun (f.graphLineGroupoids_prop i) M).symm.to_iff

local notation "E" => graphLineImageEquivalence f

variable {i : LocallyDiscrete (Over S)ᵒᵖ}

-- Use the pullback diagram appearing in the codomain of graph pushforward.
local instance : @Pseudofunctor.ObjectProperty.IsClosedUnderMapObj _ _
    (overDiagram (Over.pullback f ⋙ Over.forget X)).core (QQ) :=
  inferInstanceAs (QQ).IsClosedUnderMapObj

@[simp] theorem graphLineImageEquivalence_hom_obj (M : (PP).Obj i) :
    (((E).hom.app i).toFunctor.obj M).obj = M.obj := by
  unfold graphLineImageEquivalence
  erw [Pseudofunctor.ObjectProperty.equivalenceOfIff_hom,
    Pseudofunctor.ObjectProperty.ιOfLE_app_obj]

@[simp] theorem graphLineImageEquivalence_inv_obj (M : (QQ).Obj i) :
    (((E).inv.app i).toFunctor.obj M).obj = M.obj := by
  unfold graphLineImageEquivalence
  erw [Pseudofunctor.ObjectProperty.equivalenceOfIff_inv,
    Pseudofunctor.ObjectProperty.ιOfLE_app_obj]

@[simp] theorem graphLineImageEquivalence_hom_map_hom {M N : (PP).Obj i} (φ : M ⟶ N) :
    (((E).hom.app i).toFunctor.map φ).hom =
      eqToHom (graphLineImageEquivalence_hom_obj f M) ≫ φ.hom ≫
        eqToHom (graphLineImageEquivalence_hom_obj f N).symm := by
  generalize graphLineImageEquivalence_hom_obj f M = hM
  generalize (graphLineImageEquivalence_hom_obj f N).symm = hN
  revert hM hN
  unfold graphLineImageEquivalence
  erw [Pseudofunctor.ObjectProperty.equivalenceOfIff_hom,
    Pseudofunctor.ObjectProperty.ιOfLE_app_map]
  intros
  rfl

@[simp] theorem graphLineImageEquivalence_inv_map_hom {M N : (QQ).Obj i} (φ : M ⟶ N) :
    (((E).inv.app i).toFunctor.map φ).hom =
      eqToHom (graphLineImageEquivalence_inv_obj f M) ≫ φ.hom ≫
        eqToHom (graphLineImageEquivalence_inv_obj f N).symm := by
  generalize graphLineImageEquivalence_inv_obj f M = hM
  generalize (graphLineImageEquivalence_inv_obj f N).symm = hN
  revert hM hN
  unfold graphLineImageEquivalence
  erw [Pseudofunctor.ObjectProperty.equivalenceOfIff_inv,
    Pseudofunctor.ObjectProperty.ιOfLE_app_map]
  intros
  rfl

/-- Points with a coefficient line satisfy fpqc descent by comparison
with quasi-coherent graph sheaves. -/
instance pointsWithLine_isStack :
    (pointsWithLine f).IsStack (Scheme.fpqcTopology.over S) := by
  let e := (pointsWithLinePushforward f).essImageEquivalence.trans (E)
  exact (Pseudofunctor.isStack_iff_of_isEquivalence e.hom
    (fun _ ↦ e.isEquivalence_hom_app _)).mpr (f.graphLineGroupoids_isStack)

end AlgebraicGeometry.Scheme.Modules
