/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Diagram.Realization
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Diagram.Lifts
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Diagram.Prestack
public import QPainleve.AlgebraicGeometry.Sites.Fpqc.Slice

/-! # The stack of labelled modules with local conditions -/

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

open CategoryTheory.Mod (Labelled)

variable [P.IsClosedUnderIsomorphisms]
    (ha : ∀ {U V : Over B} (a : U ⟶ V), IsIso (algebraAtMap A a).hom)
    (hq : ∀ (X : Over B) (M : P.Obj (O X)), M.obj.W.X.IsQuasicoherent)
    (hs : ∀ (X : Over B) (M : P.Obj (O X)) l k,
      (Subobject.underlying.obj (M.obj.step l k)).IsQuasicoherent)

include ha hq hs

/-- Descent is effective for any flat fpqc covering family detecting the property. -/
theorem labelled_isStackFor [∀ i, Flat (f i).left]
    (hf : Sieve.ofArrows _ (fun i ↦ (f i).left) ∈ Scheme.fpqcTopology Y.left)
    (detect : ∀ M : Labelled I G (algebraAt A Y).X, M.W.X.IsQuasicoherent →
      (∀ i, P.prop (O (T i)) ((A.labelledMap I G (f i).op.toLoc).obj M)) → P.prop (O Y) M) :
    P.fullsubcategory.IsStackFor (Presieve.ofArrows T f) := by
  rw [Pseudofunctor.isStackFor_ofArrows_iff]
  have h := labelled_isPrestack.{u, v, w} P (fun g ↦ (ha g).epi_of_iso) hq
  have hc : Sieve.ofArrows T f ∈ Scheme.fpqcTopology.over B Y := by
    rwa [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  let ff := P.fullsubcategory.fullyFaithfulToDescentData f hc
  refine ⟨ff.faithful, ff.full, ⟨fun D ↦ ?_⟩⟩
  have hD (i : J) := hq (T i) (D.obj i)
  obtain ⟨M, hM, e, t, ht⟩ := exists_labelled_lifts.{u, v, w} f P D hD ha hf
    (fun i ↦ hs (T i) (D.obj i)) detect
  obtain ⟨a⟩ := nonempty_iso_of_lifts.{u, v, w} f P D hD M hM e t ht
  exact ⟨M, ⟨a.symm⟩⟩

/-- A local condition on labelled quasi-coherent modules and quasi-coherent
steps defines an fpqc stack for a cartesian algebra family. -/
theorem labelled_isStack
    (detect : ∀ {Y : Over B} {J : Type (max u v w + 1)} {T : J → Over B}
      (g : ∀ i, T i ⟶ Y) [∀ i, Flat (g i).left],
      Sieve.ofArrows _ (fun i ↦ (g i).left) ∈ Scheme.fpqcTopology Y.left →
      ∀ M : Labelled I G (algebraAt A Y).X, M.W.X.IsQuasicoherent →
        (∀ i, P.prop (O (T i)) ((A.labelledMap I G (g i).op.toLoc).obj M)) → P.prop (O Y) M) :
    P.fullsubcategory.IsStack (Scheme.fpqcTopology.over B) := by
  refine isStack_over_fpqc_of_flat fun f hflat hf ↦ ?_
  exact labelled_isStackFor.{u, v, w} f P ha hq hs hf (detect f hf)

end AlgebraicGeometry.Scheme.Modules.Filtration
