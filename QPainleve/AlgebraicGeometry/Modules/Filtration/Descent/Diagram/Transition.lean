/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Diagram.Underlying

/-! # Transition maps of the underlying quasi-coherent descent datum -/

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

open CategoryTheory.Mod (Labelled)

/-- Lift both projections of a test square to the slice over the base,
using their common composite as structure morphism. -/
abbrev sliceOverlap {B : Scheme.{u}} {Y : Over B} {T : J → Over B}
    (f : ∀ i, T i ⟶ Y) {X : Scheme.{u}} {i j : J}
    {p : X ⟶ (T i).left} {q : X ⟶ (T j).left}
    (s : CommSq p q (f i).left (f j).left) :
    let U := Over.mk ((p ≫ (f i).left) ≫ Y.hom)
    {t : (U ⟶ T i) × (U ⟶ T j) // t.2 ≫ f j = t.1 ≫ f i} :=
  ⟨⟨Over.homMk p (by simp), Over.homMk q (by
    change q ≫ (T j).hom = (p ≫ (f i).left) ≫ Y.hom
    rw [s.w, Category.assoc, Over.w])⟩, Over.OverMorphism.ext s.w.symm⟩

open CategoryTheory.Limits hiding pullback

/-- The projections of a pairwise overlap of the covering family, as slice arrows. -/
abbrev coverOverlap {B : Scheme.{u}} {Y : Over B} {T : J → Over B}
    (f : ∀ i, T i ⟶ Y) (i j : J) :=
  sliceOverlap f (i := i) (j := j) (IsPullback.of_hasPullback (f i).left (f j).left).toCommSq

/-- On any common test scheme, the transition of the underlying datum
is induced by an isomorphism respecting the scalar action and all steps. -/
theorem exists_labelled_transition {X : Over B} {i j : J} (p : X ⟶ T i) (q : X ⟶ T j)
    (h : q ≫ f j = p ≫ f i) :
    ∃ t : (A.labelledMap I G p.op.toLoc).obj (localStructures.{u, v, w} f P D hq i).labelled ⟶
        (A.labelledMap I G q.op.toLoc).obj (localStructures.{u, v, w} f P D hq j).labelled,
      t.iso.hom.hom =
        descentTransition (underlyingDatum.{u, v, w} f P D hq)
          (show CommSq p.left q.left (f i).left (f j).left from
            ⟨congrArg Over.Hom.left h.symm⟩) := by
  let a := localStructures_labelled.{u, v, w} f P D hq i
  let b := localStructures_labelled.{u, v, w} f P D hq j
  refine ⟨(A.labelledMap I G p.op.toLoc).map (eqToHom a) ≫
    (D.hom (p ≫ f i) p q rfl h).hom ≫ (A.labelledMap I G q.op.toLoc).map (eqToHom b.symm), ?_⟩
  have he {U : Over B} {L M : Labelled I G (algebraAt A U).X} (e : L = M) :
      (eqToHom e).iso.hom.hom = eqToHom (congrArg (fun Z ↦ Z.W.X) e) := by
    subst M
    rfl
  unfold descentTransition
  erw [underlyingDatum_hom.{u, v, w} f P D hq _ p q rfl h]
  change (pullback p.left).map (eqToHom a).iso.hom.hom ≫
    (D.hom (p ≫ f i) p q rfl h).hom.iso.hom.hom ≫
      (pullback q.left).map (eqToHom b.symm).iso.hom.hom = _
  erw [he, he]

end AlgebraicGeometry.Scheme.Modules.Filtration
