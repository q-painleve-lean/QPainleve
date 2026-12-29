/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Labelled.Tensor.Action
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Transitions
public import QPainleve.AlgebraicGeometry.Modules.Labelled.Tensor.Lines
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.ObjectProperty

/-! # Tensoring a full subfamily of labelled modules by lines -/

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

local notation "𝓛" => Pseudofunctor.core (Pseudofunctor.ObjectProperty.fullsubcategory (linesOn X))

/-- The line action on any full pullback-stable family closed under twisting. -/
@[expose] def tensorLines :
    pointwiseProd P.fullsubcategory (𝓛) ⟶ P.fullsubcategory :=
  P.lift (pointwiseProd.map P.ι (𝟙 (𝓛)) ≫ A.labelledLineAction I G) (fun i M ↦ by
    obtain ⟨⟨j⟩⟩ := i
    exact h j M.2.of _ M.1.property)

local notation "T" => tensorLines P h

/-- On each fibre this is the uncurried action of a varying line. -/
theorem tensorLines_app_toFunctor (i : J) :
    ((T).app ⟨op i⟩).toFunctor =
      Functor.uncurry.obj
        (CategoryTheory.ObjectProperty.tensorLines (labelledPropertyAt P i) (h i)).flip := by
  rfl

local notation "D" => Pseudofunctor.pointwiseProd
  (Pseudofunctor.ObjectProperty.fullsubcategory P) (𝓛)
local notation "O" i:arg => LocallyDiscrete.mk (op i)

/-- The morphism on ambient modules is the tensor product of both given maps. -/
@[simp] theorem tensorLines_app_map_hom_iso_hom_hom (i : J)
    {M N : (D).obj (O i)} (g : M ⟶ N) :
    (((T).app (O i)).toFunctor.map g).hom.iso.hom.hom =
      g.1.hom.iso.hom.hom ⊗ₘ g.2.iso.hom.hom :=
  A.labelledLineTensor_map_iso_hom_hom I G
    (x := (M.1.obj, M.2)) (y := (N.1.obj, N.2)) (g.1.hom, g.2)

local notation "ι" => pointwiseProd.map P.ι (𝟙 (𝓛))
local notation "α" => MonoidFamily.labelledLineAction A I G

/-- After forgetting the property the pullback comparison is the original tensorator. -/
theorem tensorLines_naturality_app {i j : LocallyDiscrete Jᵒᵖ} (f : i ⟶ j)
    (M : (D).obj i) :
    (P.prop j).ι.mapIso ((Cat.Hom.toNatIso ((T).naturality f)).app M) =
      (Cat.Hom.toNatIso ((α).naturality f)).app (M.1.obj, M.2) := by
  apply Iso.ext
  change (((ι) ≫ (α)).naturality f).hom.toNatTrans.app M = _
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  have hid : ((ι).naturality f).hom.toNatTrans.app M = 𝟙 _ := by
    exact CategoryTheory.Prod.hom_ext rfl
      (Pseudofunctor.StrongTrans.id_naturality_hom_app f M.2)
  erw [hid, Functor.map_id, Category.id_comp]
  rfl

/-- The forward comparison retains the tensorator of pullback. -/
@[simp] theorem tensorLines_naturality_hom_app_hom_iso_hom_hom
    {i j : J} (f : i ⟶ j) (M : (D).obj (O j)) :
    (((T).naturality f.op.toLoc).hom.toNatTrans.app M).hom.iso.hom.hom =
      Functor.LaxMonoidal.μ (pullback (X.map f)) M.1.obj.W.X M.2.of.obj := by
  have H := congrArg (fun u ↦ u.hom.iso.hom.hom) (tensorLines_naturality_app P h f.op.toLoc M)
  exact H.trans <| A.labelledLineAction_naturality_hom_app_iso_hom_hom I G
    f.op.toLoc (M.1.obj, M.2)

/-- The inverse comparison retains the inverse tensorator of pullback. -/
@[simp] theorem tensorLines_naturality_inv_app_hom_iso_hom_hom
    {i j : J} (f : i ⟶ j) (M : (D).obj (O j)) :
    (((T).naturality f.op.toLoc).inv.toNatTrans.app M).hom.iso.hom.hom =
      Functor.OplaxMonoidal.δ (pullback (X.map f)) M.1.obj.W.X M.2.of.obj := by
  have H := congrArg (fun u ↦ u.inv.iso.hom.hom) (tensorLines_naturality_app P h f.op.toLoc M)
  exact H.trans <| A.labelledLineAction_naturality_inv_app_iso_hom_hom I G
    f.op.toLoc (M.1.obj, M.2)

end CategoryTheory.Pseudofunctor.ObjectProperty
