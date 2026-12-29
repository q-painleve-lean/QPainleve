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
import QPainleve.CategoryTheory.EqToHom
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
local notation "α" => MonoidFamily.labelledTensorAction A I G (linesOn X)
local notation "ι" => pointwiseProd.map P.ι (𝟙 (𝓛))

private theorem inclusion_obj (i : LocallyDiscrete Jᵒᵖ)
    (M : P.fullsubcategory.obj i × (𝓛).obj i) :
    ((ι).app i).toFunctor.obj M = (M.1.obj, M.2) :=
  Functor.congr_obj (pointwiseProd.map_app_toFunctor P.ι (𝟙 (𝓛)) i) M

/-- The line action on any full pullback-stable family closed under twisting. -/
def tensorLines :
    pointwiseProd P.fullsubcategory (𝓛) ⟶ P.fullsubcategory :=
  P.lift ((ι) ≫ (α)) (fun i M ↦ by
    obtain ⟨⟨j⟩⟩ := i
    change (P.prop _) (((α).app ⟨op j⟩).toFunctor.obj (((ι).app ⟨op j⟩).toFunctor.obj M))
    rw [inclusion_obj]
    erw [A.labelledTensorAction_app_toFunctor I G (linesOn X) ⟨op j⟩,
      A.labelledTensor_obj I G (linesOn X) (i := ⟨op j⟩)]
    exact h j M.2.of _ M.1.property)

local notation "T" => tensorLines P h

private theorem tensorLines_comp_ι (i : J) :
    ((T).app ⟨op i⟩).toFunctor ⋙ (labelledPropertyAt P i).ι =
      (labelledPropertyAt P i).ι.prod (𝟭 (Core (InvertibleSheaf (X.obj i)))) ⋙
        A.labelledTensor I G (linesOn X) ⟨op i⟩ := by
  change ((ι).app ⟨op i⟩).toFunctor ⋙ ((α).app ⟨op i⟩).toFunctor = _
  rw [pointwiseProd.map_app_toFunctor, MonoidFamily.labelledTensorAction_app_toFunctor]
  rfl

/-- On each fibre this is the uncurried action of a varying line. -/
theorem tensorLines_app_toFunctor (i : J) :
    ((T).app ⟨op i⟩).toFunctor =
      Functor.uncurry.obj
        (CategoryTheory.ObjectProperty.tensorLines (labelledPropertyAt P i) (h i)).flip := by
  apply Functor.eq_of_comp_eq_comp_of_faithful (W := (labelledPropertyAt P i).ι)
    (fun _ _ he ↦ CategoryTheory.ObjectProperty.FullSubcategory.ext he)
  refine (tensorLines_comp_ι P h i).trans ?_
  have he := A.labelledTensor_eq_uncurry I G (linesOn X) ⟨op i⟩
  exact (congrArg (fun B ↦ (labelledPropertyAt P i).ι.prod
    (𝟭 (Core (InvertibleSheaf (X.obj i)))) ⋙ B) he).trans
    (CategoryTheory.ObjectProperty.tensorLines_uncurry_comp_ι (labelledPropertyAt P i) (h i)).symm

local notation "D" => Pseudofunctor.pointwiseProd
  (Pseudofunctor.ObjectProperty.fullsubcategory P) (𝓛)
local notation "O" i:arg => LocallyDiscrete.mk (op i)

@[simp] theorem tensorLines_app_obj_obj (i : J) (M : (D).obj (O i)) :
    (((T).app (O i)).toFunctor.obj M).obj =
      (tensorBy (A := (algebraAt A i).X) M.2.of.obj).obj M.1.obj :=
  (Functor.congr_obj (tensorLines_comp_ι P h i) M).trans
    (A.labelledTensor_obj I G (linesOn X) (M.1.obj, M.2))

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
  let V := Mod.Labelled.forget (I := I) (G := G) ⋙ Mod.forget (algebraAt A i).X
  exact V.map_eqToHom_comp_of_eq
    (Functor.congr_hom (tensorLines_comp_ι P h i) g)
    (A.labelledTensor_map_iso_hom_hom I G (linesOn X) a)

/-- After forgetting the property the pullback comparison is the original tensorator. -/
private theorem tensorLines_naturality_app {i j : LocallyDiscrete Jᵒᵖ} (f : i ⟶ j)
    (M : (D).obj i) :
    (P.prop j).ι.mapIso ((Cat.Hom.toNatIso ((T).naturality f)).app M) =
      eqToIso (congrArg ((α).app j).toFunctor.obj
        (inclusion_obj P j (((D).map f).toFunctor.obj M))) ≪≫
      (Cat.Hom.toNatIso ((α).naturality f)).app (M.1.obj, M.2) ≪≫
      eqToIso (congrArg ((A.labelled I G).map f).toFunctor.obj
        (congrArg ((α).app i).toFunctor.obj (inclusion_obj P i M).symm)) := by
  apply Iso.ext
  change (((ι) ≫ (α)).naturality f).hom.toNatTrans.app M = _
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  rw [pointwiseProd.map_naturality_hom_toNatTrans_app]
  have hid : Prod.mkHom ((P.ι.naturality f).hom.toNatTrans.app M.1)
      (((𝟙 (𝓛) : (𝓛) ⟶ (𝓛)).naturality f).hom.toNatTrans.app M.2) = 𝟙 _ := by
    exact CategoryTheory.Prod.hom_ext rfl
      (Pseudofunctor.StrongTrans.id_naturality_hom_app f M.2)
  erw [hid, Category.id_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (eqToHom (congrArg ((α).app j).toFunctor.obj
    (inclusion_obj P j (((D).map f).toFunctor.obj M))) ≫ ·)
    (eqToHom_naturality ((α).naturality f).hom.toNatTrans.app (inclusion_obj P i M).symm).symm

private theorem transport_components {C : Type*} [Category* C] {x y x' y' : C}
    {e : x ≅ y} {d : x' ≅ y'} {hx : x = x'} {hy : y' = y}
    (he : e = eqToIso hx ≪≫ d ≪≫ eqToIso hy) :
    e.hom = eqToHom hx ≫ d.hom ≫ eqToHom hy ∧
    e.inv = eqToHom hy.symm ≫ d.inv ≫ eqToHom hx.symm := by
  subst e
  exact ⟨rfl, Category.assoc _ _ _⟩

/-- The forward comparison retains the tensorator of pullback. -/
@[simp] theorem tensorLines_naturality_hom_app_hom_iso_hom_hom
    {i j : J} (f : i ⟶ j) (M : (D).obj (O j)) :
    (((T).naturality f.op.toLoc).hom.toNatTrans.app M).hom.iso.hom.hom =
      eqToHom (congrArg (fun m ↦ m.W.X)
        (tensorLines_app_obj_obj P h i (((D).map f.op.toLoc).toFunctor.obj M))) ≫
        Functor.LaxMonoidal.μ (pullback (X.map f)) M.1.obj.W.X M.2.of.obj ≫
        eqToHom (congrArg (fun m ↦ (pullback (X.map f)).obj m.W.X)
          (tensorLines_app_obj_obj P h j M).symm) := by
  have H := (transport_components (tensorLines_naturality_app P h f.op.toLoc M)).1
  let V := Mod.Labelled.forget (I := I) (G := G) ⋙ Mod.forget (algebraAt A i).X
  have hc := V.map_eqToHom_comp_of_eq
    (A.labelledTensorAction_naturality_hom_app I G (linesOn X) f.op.toLoc (M.1.obj, M.2))
    (A.labelledTensorIso_hom_iso_hom_hom I G (linesOn X) f.op.toLoc (M.1.obj, M.2))
  exact V.map_eqToHom_comp_of_eq H hc

/-- The inverse comparison retains the inverse tensorator of pullback. -/
@[simp] theorem tensorLines_naturality_inv_app_hom_iso_hom_hom
    {i j : J} (f : i ⟶ j) (M : (D).obj (O j)) :
    (((T).naturality f.op.toLoc).inv.toNatTrans.app M).hom.iso.hom.hom =
      eqToHom (congrArg (fun m ↦ (pullback (X.map f)).obj m.W.X)
          (tensorLines_app_obj_obj P h j M)) ≫
        Functor.OplaxMonoidal.δ (pullback (X.map f)) M.1.obj.W.X M.2.of.obj ≫
        eqToHom (congrArg (fun m ↦ m.W.X)
        (tensorLines_app_obj_obj P h i (((D).map f.op.toLoc).toFunctor.obj M)).symm) := by
  have H := (transport_components (tensorLines_naturality_app P h f.op.toLoc M)).2
  let V := Mod.Labelled.forget (I := I) (G := G) ⋙ Mod.forget (algebraAt A i).X
  have hc := V.map_eqToHom_comp_of_eq
    (A.labelledTensorAction_naturality_inv_app I G (linesOn X) f.op.toLoc (M.1.obj, M.2))
    (A.labelledTensorIso_inv_iso_hom_hom I G (linesOn X) f.op.toLoc (M.1.obj, M.2))
  exact V.map_eqToHom_comp_of_eq H hc

end CategoryTheory.Pseudofunctor.ObjectProperty
