/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Diagram.Actions
public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Property
public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Diagram.Prestack
public import QPainleve.AlgebraicGeometry.Sites.Fpqc.Slice
import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Full.Descent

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

section

variable (D : P.fullsubcategory.DescentData f)
    (hq : ∀ i, (D.obj i).obj.W.X.IsQuasicoherent)

variable [∀ i, (P.prop (LocallyDiscrete.mk (op (T i)))).IsClosedUnderIsomorphisms]

/-- Realize the labels and scalar actions on a quasi-coherent realization
of the sheaf datum. The detection hypothesis is needed only for modules
with quasi-coherent underlying sheaves. -/
private theorem exists_labelled_lifts
    (ha : ∀ i, IsIso (algebraAtMap A (f i)).hom)
    (he : ∀ i j, Epi (algebraAtMap A (Over.leftPullbackFst (f i) (f j))).hom)
    [hflat : ∀ i, Flat (f i).left]
    (hf : Sieve.ofArrows _ (fun i ↦ (f i).left) ∈ Scheme.fpqcTopology Y.left)
    (hs : ∀ i l k, (Subobject.underlying.obj ((D.obj i).obj.step l k)).IsQuasicoherent)
    (detect : ∀ M : Labelled I G (algebraAt A Y).X, M.W.X.IsQuasicoherent →
      (∀ i, P.prop (O (T i)) ((A.labelledMap I G (f i).op.toLoc).obj M)) → P.prop (O Y) M) :
    ∃ (M : P.Obj (O Y)) (hM : M.obj.W.X.IsQuasicoherent)
      (e : (qcohPseudofunctor.toDescentData (fun i ↦ (f i).left)).obj ⟨M.obj.W.X, hM⟩ ≅
        underlyingDatum.{u, v, w} f P D hq)
      (t : ∀ i, D.obj i ⟶ ((P.fullsubcategory.toDescentData f).obj M).obj i),
        ∀ i, (t i).hom.iso.hom.hom =
          eqToHom (underlyingDatum_obj.{u, v, w} f P D hq i).symm ≫
            (qcohPullbackIsoOfToDescentDataIso e i).inv := by
  let Z := localStructures.{u, v, w} f P D hq
  let Q (i : J) : ObjectProperty (Labelled I G (algebraAt A (T i)).X) := P.prop (O (T i))
  let a (i : J) : (algebraAt A (T i)).X ⟶ (pullback (f i).left).obj (algebraAt A Y).X :=
    (algebraAtMap A (f i)).hom
  have pres (i : J) (M : P.Obj (O Y)) :=
    P.map_obj M.property (f i).op.toLoc
  let Δ := underlyingDatum.{u, v, w} f P D hq
  exact @HasDescentStructure.effective_lifts Y.left J (fun i ↦ (T i).left)
    (fun i ↦ (f i).left) I G (algebraAt A Y).X (algebraAt A Y).mon
    (fun i ↦ (algebraAt A (T i)).X) (fun i ↦ (algebraAt A (T i)).mon)
    a (fun i ↦ algebraAtMap_isMonHom A (f i)) Δ ha hflat hf (P.prop (O Y)) Q
    (fun i ↦ inferInstanceAs (P.prop (O (T i))).IsClosedUnderIsomorphisms)
    pres Z D.obj (localStructures_labelled.{u, v, w} f P D hq)
    hs (localStructures_descent.{u, v, w} f P D hq ha he) detect

end

section

variable (D : P.fullsubcategory.DescentData f)
    (hq : ∀ i, (D.obj i).obj.W.X.IsQuasicoherent)

open Pseudofunctor.DescentData

/-- A componentwise lift of a quasi-coherent realization automatically
respects the labelled transitions. -/
private theorem nonempty_iso_of_lifts (M : P.Obj (O Y)) (hM : M.obj.W.X.IsQuasicoherent)
    (e : (qcohPseudofunctor.toDescentData (fun i ↦ (f i).left)).obj ⟨M.obj.W.X, hM⟩ ≅
      underlyingDatum.{u, v, w} f P D hq)
    (t : ∀ i, D.obj i ⟶ ((P.fullsubcategory.toDescentData f).obj M).obj i)
    (ht : ∀ i, (t i).hom.iso.hom.hom =
      eqToHom (underlyingDatum_obj.{u, v, w} f P D hq i).symm ≫
        (qcohPullbackIsoOfToDescentDataIso e i).inv) :
    Nonempty (D ≅ (P.fullsubcategory.toDescentData f).obj M) := by
  refine ⟨Pseudofunctor.MonoidFamily.labelledDescentIso f P D M t ?_⟩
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

end

variable (ha : ∀ {U V : Over B} (a : U ⟶ V) [Flat a.left], IsIso (algebraAtMap A a).hom)
    (hq : ∀ (X : Over B) (M : P.Obj (O X)), M.obj.W.X.IsQuasicoherent)
    (hs : ∀ (X : Over B) (M : P.Obj (O X)) l k,
      (Subobject.underlying.obj (M.obj.step l k)).IsQuasicoherent)

/-- Descent is effective for a flat fpqc family detecting the property.
Quasi-coherence of the steps is required only on the cover. The comparison
maps need only be invertible on the members and epic on overlap projections. -/
theorem labelled_isStackFor [∀ i, Flat (f i).left]
    [∀ i, (P.prop (LocallyDiscrete.mk (op (T i)))).IsClosedUnderIsomorphisms]
    (ha : ∀ i, IsIso (algebraAtMap A (f i)).hom)
    (he : ∀ i j, Epi (algebraAtMap A (Over.leftPullbackFst (f i) (f j))).hom)
    (hY : ∀ M : P.Obj (O Y), M.obj.W.X.IsQuasicoherent)
    (ht : ∀ i (M : P.Obj (O (T i))), M.obj.W.X.IsQuasicoherent)
    (hsteps : ∀ i (M : P.Obj (O (T i))) l k,
      (Subobject.underlying.obj (M.obj.step l k)).IsQuasicoherent)
    (hf : Sieve.ofArrows _ (fun i ↦ (f i).left) ∈ Scheme.fpqcTopology Y.left)
    (detect : ∀ M : Labelled I G (algebraAt A Y).X, M.W.X.IsQuasicoherent →
      (∀ i, P.prop (O (T i)) ((A.labelledMap I G (f i).op.toLoc).obj M)) → P.prop (O Y) M) :
    P.fullsubcategory.IsStackFor (Presieve.ofArrows T f) := by
  rw [Pseudofunctor.isStackFor_ofArrows_iff]
  have hff : Nonempty (P.fullsubcategory.toDescentData f).FullyFaithful := by
    rw [Functor.FullyFaithful.nonempty_iff_map_bijective]
    intro M N
    have := hY N
    exact labelled_bijective_toDescentData_map.{u, v, w} f P
      (fun i ↦ (ha i).epi_of_iso) hf M N
  obtain ⟨ff⟩ := hff
  refine ⟨ff.faithful, ff.full, ⟨fun D ↦ ?_⟩⟩
  have hD (i : J) := ht i (D.obj i)
  obtain ⟨M, hM, e, t, ht⟩ := exists_labelled_lifts.{u, v, w} f P D hD ha he hf
    (fun i ↦ hsteps i (D.obj i)) detect
  obtain ⟨a⟩ := nonempty_iso_of_lifts.{u, v, w} f P D hD M hM e t ht
  exact ⟨M, ⟨a.symm⟩⟩

include ha hq hs

/-- A local condition on labelled quasi-coherent modules and quasi-coherent
steps defines an fpqc stack when algebra comparisons are invertible along flat maps. -/
theorem labelled_isStack [P.IsClosedUnderIsomorphisms]
    (detect : ∀ {Y : Over B} {J : Type (max u v w + 1)} {T : J → Over B}
      (g : ∀ i, T i ⟶ Y) [∀ i, Flat (g i).left],
      Sieve.ofArrows _ (fun i ↦ (g i).left) ∈ Scheme.fpqcTopology Y.left →
      ∀ M : Labelled I G (algebraAt A Y).X, M.W.X.IsQuasicoherent →
        (∀ i, P.prop (O (T i)) ((A.labelledMap I G (g i).op.toLoc).obj M)) → P.prop (O Y) M) :
    P.fullsubcategory.IsStack (Scheme.fpqcTopology.over B) := by
  refine isStack_over_fpqc_of_flat fun f hflat hf ↦ ?_
  have hproj (i j : _) : Flat (Over.leftPullbackFst (f i) (f j)).left :=
    MorphismProperty.leftPullbackFst_left (P := @Flat) _ _ (hflat j)
  exact labelled_isStackFor.{u, v, w} f P (fun i ↦ ha (f i))
    (fun i j ↦ (@ha _ _ (Over.leftPullbackFst (f i) (f j)) (hproj i j)).epi_of_iso)
    (hq _) (fun _ ↦ hq _)
    (fun _ ↦ hs _) hf (detect f hf)

end AlgebraicGeometry.Scheme.Modules.Filtration
