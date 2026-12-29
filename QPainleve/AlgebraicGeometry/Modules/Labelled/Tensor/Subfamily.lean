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
import TauCeti.CategoryTheory.Functor.LiftFaithful

/-! # Tensoring a full subfamily of labelled modules by lines -/

public noncomputable section

open CategoryTheory Bicategory MonoidalCategory Mod.Labelled Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules.Filtration Pseudofunctor
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans Pseudofunctor.MonoidFamily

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
    change (P.prop _) (((A.labelledLineAction I G).app ⟨op j⟩).toFunctor.obj (M.1.obj, M.2))
    erw [A.labelledTensorAction_app_toFunctor I G (linesOn X) ⟨op j⟩,
      A.labelledTensor_obj I G (linesOn X) (i := ⟨op j⟩)]
    exact h j M.2.of _ M.1.property)

local notation "T" => tensorLines P h

/-- On each fibre this is the uncurried action of a varying line. -/
theorem tensorLines_app_toFunctor (i : J) :
    ((T).app ⟨op i⟩).toFunctor =
      Functor.uncurry.obj
        (CategoryTheory.ObjectProperty.tensorLines (labelledPropertyAt P i) (h i)).flip := by
  apply Functor.eq_of_comp_eq_comp_of_faithful (W := (labelledPropertyAt P i).ι)
    (fun _ _ he ↦ CategoryTheory.ObjectProperty.FullSubcategory.ext he)
  have he := (A.labelledTensorAction_app_toFunctor I G (linesOn X) ⟨op i⟩).trans
    (A.labelledTensor_eq_uncurry I G (linesOn X) ⟨op i⟩)
  exact (congrArg (fun B ↦ (labelledPropertyAt P i).ι.prod
    (𝟭 (Core (InvertibleSheaf (X.obj i)))) ⋙ B) he).trans
    (CategoryTheory.ObjectProperty.tensorLines_uncurry_comp_ι (labelledPropertyAt P i) (h i)).symm

local notation "D" => Pseudofunctor.pointwiseProd
  (Pseudofunctor.ObjectProperty.fullsubcategory P) (𝓛)
local notation "O" i:arg => LocallyDiscrete.mk (op i)

theorem tensorLines_app_obj_obj (i : J) (M : (D).obj (O i)) :
    (((T).app (O i)).toFunctor.obj M).obj =
      (tensorBy (A := (algebraAt A i).X) M.2.of.obj).obj M.1.obj :=
  (Functor.congr_obj (A.labelledTensorAction_app_toFunctor I G (linesOn X) (O i))
    (M.1.obj, M.2)).trans (A.labelledTensor_obj I G (linesOn X) (M.1.obj, M.2))

/-- The morphism on ambient modules is the tensor product of both given maps. -/
@[simp] theorem tensorLines_app_map_hom_iso_hom_hom (i : J)
    {M N : (D).obj (O i)} (g : M ⟶ N) :
    (((T).app (O i)).toFunctor.map g).hom.iso.hom.hom =
      eqToHom (congrArg (fun m ↦ m.W.X) (tensorLines_app_obj_obj P h i M)) ≫
        (g.1.hom.iso.hom.hom ⊗ₘ g.2.iso.hom.hom) ≫
        eqToHom (congrArg (fun m ↦ m.W.X) (tensorLines_app_obj_obj P h i N).symm) := by
  let x := (M.1.obj, M.2)
  let y := (N.1.obj, N.2)
  let a : x ⟶ y := (g.1.hom, g.2)
  suffices ∀ (B : _ ⥤ _) (e : B = A.labelledTensor I G (linesOn X) (O i)),
      (B.map a).iso.hom.hom =
        eqToHom (congrArg (fun m ↦ m.W.X) ((Functor.congr_obj e x).trans
          (A.labelledTensor_obj I G (linesOn X) x))) ≫
          (g.1.hom.iso.hom.hom ⊗ₘ g.2.iso.hom.hom) ≫
          eqToHom (congrArg (fun m ↦ m.W.X) ((Functor.congr_obj e y).trans
            (A.labelledTensor_obj I G (linesOn X) y)).symm) from
    this _ (A.labelledTensorAction_app_toFunctor I G (linesOn X) (O i))
  rintro _ rfl
  exact A.labelledTensor_map_iso_hom_hom I G (linesOn X) a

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

private theorem map_transport {C B : Type*} [Category* C] [Category* B] (V : C ⥤ B)
    {x y x' y' : C} {a b : B} {u : x ⟶ y} {v : x' ⟶ y'} {g : a ⟶ b}
    {hx : x = x'} {hy : y' = y} {ha : V.obj x' = a} {hb : b = V.obj y'}
    (hu : u = eqToHom hx ≫ v ≫ eqToHom hy)
    (hv : V.map v = eqToHom ha ≫ g ≫ eqToHom hb) :
    V.map u = eqToHom ((congrArg V.obj hx).trans ha) ≫ g ≫
      eqToHom (hb.trans (congrArg V.obj hy)) := by
  subst x y a b
  simp [hu, hv]

/-- The forward comparison retains the tensorator of pullback. -/
@[simp] theorem tensorLines_naturality_hom_app_hom_iso_hom_hom
    {i j : J} (f : i ⟶ j) (M : (D).obj (O j)) :
    (((T).naturality f.op.toLoc).hom.toNatTrans.app M).hom.iso.hom.hom =
      eqToHom (congrArg (fun m ↦ m.W.X)
        (tensorLines_app_obj_obj P h i (((D).map f.op.toLoc).toFunctor.obj M))) ≫
        Functor.LaxMonoidal.μ (pullback (X.map f)) M.1.obj.W.X M.2.of.obj ≫
        eqToHom (congrArg (fun m ↦ (pullback (X.map f)).obj m.W.X)
          (tensorLines_app_obj_obj P h j M).symm) := by
  have H := congrArg (fun u ↦ u.hom.iso.hom.hom) (tensorLines_naturality_app P h f.op.toLoc M)
  let V := Mod.Labelled.forget (I := I) (G := G) ⋙ Mod.forget (algebraAt A i).X
  have hc := map_transport V
    (A.labelledTensorAction_naturality_hom_app I G (linesOn X) f.op.toLoc (M.1.obj, M.2))
    (A.labelledTensorIso_hom_iso_hom_hom I G (linesOn X) f.op.toLoc (M.1.obj, M.2))
  exact H.trans hc

/-- The inverse comparison retains the inverse tensorator of pullback. -/
@[simp] theorem tensorLines_naturality_inv_app_hom_iso_hom_hom
    {i j : J} (f : i ⟶ j) (M : (D).obj (O j)) :
    (((T).naturality f.op.toLoc).inv.toNatTrans.app M).hom.iso.hom.hom =
      eqToHom (congrArg (fun m ↦ (pullback (X.map f)).obj m.W.X)
          (tensorLines_app_obj_obj P h j M)) ≫
        Functor.OplaxMonoidal.δ (pullback (X.map f)) M.1.obj.W.X M.2.of.obj ≫
        eqToHom (congrArg (fun m ↦ m.W.X)
        (tensorLines_app_obj_obj P h i (((D).map f.op.toLoc).toFunctor.obj M)).symm) := by
  have H := congrArg (fun u ↦ u.inv.iso.hom.hom) (tensorLines_naturality_app P h f.op.toLoc M)
  let V := Mod.Labelled.forget (I := I) (G := G) ⋙ Mod.forget (algebraAt A i).X
  have hc := map_transport V
    (A.labelledTensorAction_naturality_inv_app I G (linesOn X) f.op.toLoc (M.1.obj, M.2))
    (A.labelledTensorIso_inv_iso_hom_hom I G (linesOn X) f.op.toLoc (M.1.obj, M.2))
  exact H.trans hc

end CategoryTheory.Pseudofunctor.ObjectProperty
