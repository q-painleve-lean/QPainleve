/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Diagram.Transition
import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Full.Descent

/-! # Lifting a realization to labelled descent data -/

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

/-- A componentwise lift of a quasi-coherent realization automatically
respects the labelled transitions. -/
theorem nonempty_iso_of_lifts (M : P.Obj (O Y)) (hM : M.obj.W.X.IsQuasicoherent)
    (e : (qcohPseudofunctor.toDescentData (fun i ↦ (f i).left)).obj ⟨M.obj.W.X, hM⟩ ≅
      underlyingDatum.{u, v, w} f P D hq)
    (t : ∀ i, D.obj i ⟶ ((P.fullsubcategory.toDescentData f).obj M).obj i)
    (ht : ∀ i, (t i).hom.iso.hom.hom =
      eqToHom (underlyingDatum_obj.{u, v, w} f P D hq i).symm ≫
        (qcohPullbackIsoOfToDescentDataIso e i).inv) :
    Nonempty (D ≅ (P.fullsubcategory.toDescentData f).obj M) := by
  refine Pseudofunctor.MonoidFamily.labelled_nonempty_iso f P D M t ?_
  intro X r i j p q hp hq'
  subst r
  have hh := descentTransition_comm (underlyingDatum.{u, v, w} f P D hq)
    (show CommSq p.left q.left (f i).left (f j).left from ⟨congrArg Over.Hom.left hq'.symm⟩) e
  unfold descentTransition at hh
  erw [underlyingDatum_hom.{u, v, w} f P D hq _ p q rfl hq'] at hh
  erw [ht, ht, modulesPseudofunctor_toDescentData_obj_hom (fun l ↦ (f l).left)
    (i := i) (j := j) (a := p.left) (b := q.left) (p ≫ f i).left
    (congrArg Over.Hom.left (rfl : p ≫ f i = p ≫ f i)) (congrArg Over.Hom.left hq') M.obj.W.X,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, hh]
  have hi := underlyingDatum_obj.{u, v, w} f P D hq i
  have hc : (pullback p.left).map (eqToHom hi.symm) ≫
      (pullback p.left).map (eqToHom hi) = 𝟙 _ := by
    exact ((pullback p.left).mapIso (eqToIso hi)).inv_hom_id
  erw [← Category.assoc, ← Category.assoc, hc, Category.id_comp, Category.assoc]

end AlgebraicGeometry.Scheme.Modules.Filtration
