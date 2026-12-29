/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Diagram.Projection

/-! # Underlying quasi-coherent descent datum of a labelled module -/

public noncomputable section

open CategoryTheory Bicategory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v w

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {B : Scheme.{max u v w}} {J : Type*} {Y : Over B} {T : J → Over B}
    (f : ∀ i, T i ⟶ Y)
    {A : Pseudofunctor.MonoidFamily (overDiagram (Over.forget B))}
    {I : Type v} {G : Type w} (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]

local notation "O" X:arg => LocallyDiscrete.mk (op X)

variable (D : P.fullsubcategory.DescentData f)
    (hq : ∀ i, (D.obj i).obj.W.X.IsQuasicoherent)

open Pseudofunctor.DescentData

/-- Underlying quasi-coherent descent datum of a labelled descent datum.
Only the components of this particular datum must be quasi-coherent. -/
def underlyingDatum :
    qcohPseudofunctor.DescentData (fun i ↦ (f i).left) :=
  isQuasicoherent.ι.liftDescentData _
    (fun X ↦ (isQuasicoherent.prop (O X)).fullyFaithfulι)
    ((overFunctor modulesPseudofunctor f).obj
      (((underlyingSheaves.{u, v, w} P).mapDescentData f).obj D))
    (M := fun i ↦ ⟨(D.obj i).obj.W.X, hq i⟩)
    (fun i ↦ eqToIso (underlyingSheaves_obj.{u, v, w} P (D.obj i)).symm)

@[simp] theorem underlyingDatum_obj (i : J) :
    ((underlyingDatum.{u, v, w} f P D hq).obj i).obj = (D.obj i).obj.W.X := by rfl

/-- The transition of the underlying sheaves over a test scheme in the slice
is the forward sheaf map of the labelled transition. -/
theorem underlyingDatum_hom {X : Over B} (r : X ⟶ Y)
    {i j : J} (p : X ⟶ T i) (q : X ⟶ T j) (hp : p ≫ f i = r) (hq' : q ≫ f j = r) :
    ((underlyingDatum.{u, v, w} f P D hq).hom r.left p.left q.left
      (congrArg Over.Hom.left hp) (congrArg Over.Hom.left hq')).hom =
      (pullback p.left).map (eqToHom (underlyingDatum_obj.{u, v, w} f P D hq i)) ≫
        (D.hom r p q hp hq').hom.iso.hom.hom ≫
          (pullback q.left).map (eqToHom (underlyingDatum_obj.{u, v, w} f P D hq j).symm) := by
  erw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]
  let L := ((underlyingSheaves.{u, v, w} P).mapDescentData f).obj D
  let E := (overFunctor modulesPseudofunctor f).obj L
  let Z (i : J) : QuasicoherentSheaf (T i).left := ⟨(D.obj i).obj.W.X, hq i⟩
  let e (i : J) : (isQuasicoherent.ι.app (O (T i).left)).toFunctor.obj (Z i) ≅ E.obj i :=
    eqToIso (underlyingSheaves_obj.{u, v, w} P (D.obj i)).symm
  have ht := isQuasicoherent.ι.mapPullHom_liftDescentData_hom _
    (fun X ↦ (isQuasicoherent.prop (O X)).fullyFaithfulι) E (M := Z) e r.left
      p.left q.left (congrArg Over.Hom.left hp) (congrArg Over.Hom.left hq')
  erw [Pseudofunctor.StrongTrans.mapPullHom_def, show
      (isQuasicoherent.ι.naturality p.left.op.toLoc).inv.toNatTrans.app (Z i) = 𝟙 _ from rfl,
    show (isQuasicoherent.ι.naturality q.left.op.toLoc).hom.toNatTrans.app (Z j) = 𝟙 _ from rfl,
    Category.id_comp, Category.comp_id] at ht
  refine ht.trans ?_
  apply (cancel_mono ((modulesPseudofunctor.map q.left.op.toLoc).toFunctor.map (e j).hom)).mp
  erw [Pseudofunctor.StrongTrans.liftDescentDataHom_comp]
  have h := underlyingSheaves_mapPullHom.{u, v, w} P (D.hom r p q hp hq')
  have hh := hom_eq_hom_homMk L r p q hp hq'
  dsimp only [E, e]
  erw [overFunctor_obj_hom, ← hh, eqToIso.hom, eqToIso.hom]
  dsimp only [L]
  apply (cancel_epi ((pullback p.left).mapIso (eqToIso
    (underlyingSheaves_obj.{u, v, w} P (D.obj i)))).hom).mp
  erw [CategoryTheory.Functor.mapIso_hom, eqToIso.hom]
  erw [← Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans,
    eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp,
    ← Category.assoc, ← h, Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans,
    eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]

open MonoidalCategory

/-- The actions and all labelled subobjects, transported to the chosen sheaves. -/
def localStructures :
    LocalStructures I G (fun i ↦ (algebraAt A (T i)).X) (underlyingDatum.{u, v, w} f P D hq) :=
  fun i ↦ cast (congrArg (Mod.Labelled.OnObject I G (algebraAt A (T i)).X)
    (underlyingDatum_obj.{u, v, w} f P D hq i).symm) ⟨(D.obj i).obj.W.mod, (D.obj i).obj.step⟩

/-- Transport along the component identification recovers the labelled object. -/
@[simp] theorem localStructures_labelled (i : J) :
    (localStructures.{u, v, w} f P D hq i).labelled = (D.obj i).obj := by rfl

/-- The action on a lifted sheaf is the given local scalar multiplication. -/
@[simp] theorem localStructures_smul (i : J) :
    (localStructures.{u, v, w} f P D hq i).1.smul =
      (algebraAt A (T i)).X ◁ eqToHom (underlyingDatum_obj.{u, v, w} f P D hq i) ≫
        (D.obj i).obj.W.mod.smul ≫ eqToHom (underlyingDatum_obj.{u, v, w} f P D hq i).symm := by
  erw [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  rfl

/-- Every step is carried along the same identification as its ambient sheaf. -/
@[simp] theorem localStructures_step (i : J) (l : I) (k : G) :
    (localStructures.{u, v, w} f P D hq i).2 l k =
      Subobject.mapIsoToOrderIso (eqToIso (underlyingDatum_obj.{u, v, w} f P D hq i)).symm
        ((D.obj i).obj.step l k) := by
  erw [eqToIso_refl, Iso.refl_symm]
  exact (Subobject.map_id ((D.obj i).obj.step l k)).symm

end AlgebraicGeometry.Scheme.Modules.Filtration
