/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Diagram.Transition
public import TauCeti.CategoryTheory.Comma.Over.LeftPullback

/-! # Descent of all the labelled subobjects -/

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

open CategoryTheory.Limits hiding pullback

/-- Every labelled step is identified on the overlaps. This holds before
any covering, flatness, or invertibility hypotheses on the scalar maps. -/
theorem localStructures_steps (l : I) (k : G) :
    HasDescentSubobjects (underlyingDatum.{u, v, w} f P D hq)
      (fun i ↦ (localStructures.{u, v, w} f P D hq i).2 l k) := by
  intro i j
  let a := Over.leftPullbackFst (f i) (f j)
  let b := Over.leftPullbackSnd (f i) (f j)
  obtain ⟨t, ht⟩ := exists_labelled_transition.{u, v, w} f P D hq a b
    (Over.leftPullback_condition (f i) (f j)).symm
  let e := (Mod.forget _).mapIso t.iso
  have hh : descentTransitionIso (underlyingDatum.{u, v, w} f P D hq)
      (IsPullback.of_hasPullback (f i).left (f j).left).toCommSq = e :=
    Iso.ext ht.symm
  unfold SubobjectsCommute
  rw [hh]
  have hs := t.map_step l k
  erw [Pseudofunctor.MonoidFamily.labelledMap_obj_step,
    Pseudofunctor.MonoidFamily.labelledMap_obj_step] at hs
  rw [pulled_eq_imageSubobject, pulled_eq_imageSubobject]
  exact hs

end AlgebraicGeometry.Scheme.Modules.Filtration
