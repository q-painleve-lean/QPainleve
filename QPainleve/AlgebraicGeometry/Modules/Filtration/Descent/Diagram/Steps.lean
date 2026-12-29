/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Diagram.Transition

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
    HasDescentSubobjects (underlyingDatum.{u,v,w} f P D hq)
      (fun i ↦ (localStructures.{u,v,w} f P D hq i).2 l k) := by
  intro i j
  let p := pullback.fst (f i).left (f j).left
  let q := pullback.snd (f i).left (f j).left
  let X := Over.mk ((p ≫ (f i).left) ≫ Y.hom)
  let a : X ⟶ T i := Over.homMk p (by simp [X])
  let b : X ⟶ T j := Over.homMk q (by
    change q ≫ (T j).hom = (p ≫ (f i).left) ≫ Y.hom
    rw [show p ≫ (f i).left = q ≫ (f j).left from pullback.condition, Category.assoc, Over.w])
  have he : b ≫ f j = a ≫ f i := Over.OverMorphism.ext pullback.condition.symm
  let t := D.hom (a ≫ f i) a b rfl he
  let e := (Mod.forget (A.obj (O X)).X).mapIso t.hom.iso
  have hh : descentTransitionIso (underlyingDatum.{u,v,w} f P D hq)
      (IsPullback.of_hasPullback (f i).left (f j).left).toCommSq = e :=
    Iso.ext (underlyingDatum_hom.{u,v,w} f P D hq _ a b rfl he)
  unfold SubobjectsCommute
  rw [hh]
  have hs := t.hom.map_step l k
  erw [Pseudofunctor.MonoidFamily.labelledMap_obj_step,
    Pseudofunctor.MonoidFamily.labelledMap_obj_step] at hs
  rw [pulled_eq_imageSubobject, pulled_eq_imageSubobject]
  exact hs

end AlgebraicGeometry.Scheme.Modules.Filtration
