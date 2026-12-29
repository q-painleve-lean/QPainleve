/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Diagram.Steps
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

/-- The cover comparisons identify the algebras. On the first projections
of pairwise overlaps even epimorphisms suffice for action compatibility. -/
theorem localStructures_descent
    (ha : ∀ i, IsIso (algebraAtMap A (f i)).hom)
    (he : ∀ i j, Epi (algebraAtMap A (Over.coverOverlap f i j).val.1).hom) :
    @HasDescentStructure Y.left J (fun i ↦ (T i).left) (fun i ↦ (f i).left) I G
      (algebraAt A Y).X (fun i ↦ (algebraAt A (T i)).X) (fun i ↦ (algebraAt A (T i)).mon)
      (fun i ↦ (algebraAtMap A (f i)).hom) _ (localStructures.{u, v, w} f P D hq)
      ha := by
  refine @HasDescentStructure.mk _ _ _ _ _ _ _ _ _ _ _ _ ha
    ?_ (localStructures_steps.{u, v, w} f P D hq)
  intro i j
  let z := Over.coverOverlap f i j
  let p := pullback.fst (f i).left (f j).left
  let q := pullback.snd (f i).left (f j).left
  let U := Over.mk ((p ≫ (f i).left) ≫ Y.hom)
  let a : U ⟶ T i := z.val.1
  let b : U ⟶ T j := z.val.2
  obtain ⟨t, ht⟩ := exists_labelled_transition.{u, v, w} f P D hq a b z.property
  have hi : IsIso (C := (T j).left.Modules) (algebraAtMap A (f j)).hom := ha j
  have hai : Epi (C := U.left.Modules) (algebraAtMap A a).hom := he i j
  let c := ((pullback p).map (algebraAtMap A (f i)).hom ≫
    (pullbackCompIsoOfCommSq (IsPullback.of_hasPullback (f i).left (f j).left).toCommSq).hom.app
      (algebraAt A Y).X) ≫ (pullback q).map (@inv _ _ _ _ (algebraAtMap A (f j)).hom hi)
  have hc : (algebraAtMap A a).hom ≫ c = (algebraAtMap A b).hom := by
    have H := algebraAtMap_commSq A (show CommSq a b (f i) (f j) from ⟨z.property.symm⟩)
    unfold c
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [H, Category.assoc,
      ← CategoryTheory.Functor.map_comp, @IsIso.hom_inv_id _ _ _ _ _ hi,
      CategoryTheory.Functor.map_id, Category.comp_id]
  unfold ActionsCommute
  erw [← ht]
  refine @Mod.baseChange_intertwine (T i).left.Modules (T j).left.Modules U.left.Modules
    _ _ _ _ _ _ _ (algebraAt A (T i)).mon _ (algebraAt A (T j)).mon _ (algebraAt A U).mon
    (pullback p) (pullback q) _ _ (algebraAtMap A a).hom (algebraAtMap A b).hom
    (algebraAtMap_isMonHom A a) (algebraAtMap_isMonHom A b)
    (localStructures.{u, v, w} f P D hq i).labelled.W
    (localStructures.{u, v, w} f P D hq j).labelled.W ?_ c hc t.iso.hom
  exact (tensorRight _).map_epi (algebraAtMap A a).hom

end AlgebraicGeometry.Scheme.Modules.Filtration
