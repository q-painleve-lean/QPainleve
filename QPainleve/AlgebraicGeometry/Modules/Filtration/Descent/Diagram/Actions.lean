/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Diagram.Steps
public import QPainleve.CategoryTheory.Monoidal.Mod.BaseChange.Intertwine
public import QPainleve.AlgebraicGeometry.Modules.Pullback.Diagram.Square

/-! # Descent of the scalar action and labelled structure -/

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
open MonoidalCategory

/-- A descent datum for a cartesian algebra family satisfies both
structure conditions for effective descent. -/
theorem localStructures_descent
    (ha : ∀ {U V : Over B} (a : U ⟶ V), IsIso (algebraAtMap A a).hom) :
    @HasDescentStructure Y.left J (fun i ↦ (T i).left) (fun i ↦ (f i).left) I G
      (algebraAt A Y).X (fun i ↦ (algebraAt A (T i)).X) (fun i ↦ (algebraAt A (T i)).mon)
      (fun i ↦ (algebraAtMap A (f i)).hom) _ (localStructures.{u,v,w} f P D hq)
      (fun i ↦ ha (f i)) := by
  refine @HasDescentStructure.mk _ _ _ _ _ _ _ _ _ _ _ _ (fun i ↦ ha (f i))
    ?_ (localStructures_steps.{u,v,w} f P D hq)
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
  have hi : IsIso (C := (T j).left.Modules) (algebraAtMap A (f j)).hom := ha (f j)
  have hai : IsIso (C := X.left.Modules) (algebraAtMap A a).hom := ha a
  let c := ((pullback p).map (algebraAtMap A (f i)).hom ≫
    (pullbackCompIsoOfCommSq (IsPullback.of_hasPullback (f i).left (f j).left).toCommSq).hom.app
      (algebraAt A Y).X) ≫ (pullback q).map (@inv _ _ _ _ (algebraAtMap A (f j)).hom hi)
  have hc : (algebraAtMap A a).hom ≫ c = (algebraAtMap A b).hom := by
    have H := algebraAtMap_commSq A (show CommSq a b (f i) (f j) from ⟨he.symm⟩)
    unfold c
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [H, Category.assoc,
      ← CategoryTheory.Functor.map_comp, @IsIso.hom_inv_id _ _ _ _ _ hi,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have ht := underlyingDatum_hom.{u,v,w} f P D hq _ a b rfl he
  unfold ActionsCommute descentTransition
  erw [ht]
  refine @Mod.baseChange_intertwine (T i).left.Modules (T j).left.Modules X.left.Modules
    _ _ _ _ _ _ _ (algebraAt A (T i)).mon _ (algebraAt A (T j)).mon _ (algebraAt A X).mon
    (pullback p) (pullback q) _ _ (algebraAtMap A a).hom (algebraAtMap A b).hom
    (algebraAtMap_isMonHom A a) (algebraAtMap_isMonHom A b)
    (D.obj i).obj.W (D.obj j).obj.W ?_ c hc t.hom.iso.hom
  exact (whiskerRightIso (@asIso _ _ _ _ _ hai) _).isIso_hom.epi_of_iso

end AlgebraicGeometry.Scheme.Modules.Filtration
