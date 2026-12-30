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

open Pseudofunctor.ObjectProperty

local notation "E" => graphLineImageEquivalence f

variable {i : LocallyDiscrete (Over S)ᵒᵖ}

-- Use the pullback diagram appearing in the codomain of graph pushforward.
local instance : @Pseudofunctor.ObjectProperty.IsClosedUnderMapObj _ _
    (overDiagram (Over.pullback f ⋙ Over.forget X)).core (QQ) :=
  inferInstanceAs (QQ).IsClosedUnderMapObj

@[simp] theorem graphLineImageEquivalence_hom_obj (M : (PP).Obj i) :
    (((E).hom.app i).toFunctor.obj M).obj = M.obj := by
  unfold graphLineImageEquivalence
  erw [equivalenceOfIff_hom, ιOfLE_app_obj]

@[simp] theorem graphLineImageEquivalence_inv_obj (M : (QQ).Obj i) :
    (((E).inv.app i).toFunctor.obj M).obj = M.obj := by
  unfold graphLineImageEquivalence
  erw [equivalenceOfIff_inv, ιOfLE_app_obj]

@[simp] theorem graphLineImageEquivalence_hom_map_hom {M N : (PP).Obj i} (φ : M ⟶ N) :
    (((E).hom.app i).toFunctor.map φ).hom =
      eqToHom (graphLineImageEquivalence_hom_obj f M) ≫ φ.hom ≫
        eqToHom (graphLineImageEquivalence_hom_obj f N).symm := by
  generalize graphLineImageEquivalence_hom_obj f M = hM
  generalize (graphLineImageEquivalence_hom_obj f N).symm = hN
  revert hM hN
  unfold graphLineImageEquivalence
  erw [equivalenceOfIff_hom, ιOfLE_app_map]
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
  erw [equivalenceOfIff_inv, ιOfLE_app_map]
  intros
  rfl

variable {j : LocallyDiscrete (Over S)ᵒᵖ}

/-- The forward comparison commutes strictly with pullback. -/
theorem graphLineImageEquivalence_hom_map_obj (a : i ⟶ j) (M : (PP).Obj i) :
    ((E).hom.app j).toFunctor.obj (((PP).map a).obj M) =
      ((QQ).map a).obj (((E).hom.app i).toFunctor.obj M) := by
  unfold graphLineImageEquivalence
  erw [equivalenceOfIff_hom]
  apply ιOfLE_map_obj

@[simp] theorem graphLineImageEquivalence_hom_naturality_hom_app (a : i ⟶ j)
    (M : (PP).Obj i) :
    ((E).hom.naturality a).hom.toNatTrans.app M =
      eqToHom (graphLineImageEquivalence_hom_map_obj f a M) := by
  generalize graphLineImageEquivalence_hom_map_obj f a M = h
  revert h
  unfold graphLineImageEquivalence
  erw [equivalenceOfIff_hom, ιOfLE_naturality_hom_app]
  intro
  rfl

@[simp] theorem graphLineImageEquivalence_hom_naturality_inv_app (a : i ⟶ j)
    (M : (PP).Obj i) :
    ((E).hom.naturality a).inv.toNatTrans.app M =
      eqToHom (graphLineImageEquivalence_hom_map_obj f a M).symm := by
  generalize graphLineImageEquivalence_hom_map_obj f a M = h
  revert h
  unfold graphLineImageEquivalence
  erw [equivalenceOfIff_hom, ιOfLE_naturality_inv_app]
  intro
  rfl

/-- The inverse comparison commutes strictly with pullback. -/
theorem graphLineImageEquivalence_inv_map_obj (a : i ⟶ j) (M : (QQ).Obj i) :
    ((E).inv.app j).toFunctor.obj (((QQ).map a).obj M) =
      ((PP).map a).obj (((E).inv.app i).toFunctor.obj M) := by
  unfold graphLineImageEquivalence
  erw [equivalenceOfIff_inv]
  apply ιOfLE_map_obj

@[simp] theorem graphLineImageEquivalence_inv_naturality_hom_app (a : i ⟶ j)
    (M : (QQ).Obj i) :
    ((E).inv.naturality a).hom.toNatTrans.app M =
      eqToHom (graphLineImageEquivalence_inv_map_obj f a M) := by
  generalize graphLineImageEquivalence_inv_map_obj f a M = h
  revert h
  unfold graphLineImageEquivalence
  erw [equivalenceOfIff_inv, ιOfLE_naturality_hom_app]
  intro
  rfl

@[simp] theorem graphLineImageEquivalence_inv_naturality_inv_app (a : i ⟶ j)
    (M : (QQ).Obj i) :
    ((E).inv.naturality a).inv.toNatTrans.app M =
      eqToHom (graphLineImageEquivalence_inv_map_obj f a M).symm := by
  generalize graphLineImageEquivalence_inv_map_obj f a M = h
  revert h
  unfold graphLineImageEquivalence
  erw [equivalenceOfIff_inv, ιOfLE_naturality_inv_app]
  intro
  rfl

@[simp] theorem graphLineImageEquivalence_unit :
    (E).unit = eqToIso (by
      unfold graphLineImageEquivalence
      erw [equivalenceOfIff_hom, equivalenceOfIff_inv, ιOfLE_comp, ιOfLE_refl]) := by
  unfold graphLineImageEquivalence
  erw [equivalenceOfIff_unit]
  rfl

@[simp] theorem graphLineImageEquivalence_counit :
    (E).counit = eqToIso (by
      unfold graphLineImageEquivalence
      erw [equivalenceOfIff_inv, equivalenceOfIff_hom, ιOfLE_comp, ιOfLE_refl]
      rfl) := by
  unfold graphLineImageEquivalence
  erw [equivalenceOfIff_counit]
  rfl

/-- Points with a coefficient line satisfy fpqc descent by comparison
with quasi-coherent graph sheaves. -/
instance pointsWithLine_isStack :
    (pointsWithLine f).IsStack (Scheme.fpqcTopology.over S) := by
  let e := (pointsWithLinePushforward f).essImageEquivalence.trans (E)
  exact (Pseudofunctor.isStack_iff_of_isEquivalence e.hom
    (fun _ ↦ e.isEquivalence_hom_app _)).mpr (f.graphLineGroupoids_isStack)

end AlgebraicGeometry.Scheme.Modules
