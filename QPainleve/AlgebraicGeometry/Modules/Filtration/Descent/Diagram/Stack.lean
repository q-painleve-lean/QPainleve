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
    (he : ∀ i j, Epi (algebraAtMap A (Over.coverOverlap f i j).val.1).hom)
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
  have hproj (i j : _) : Flat (Over.coverOverlap f i j).val.1.left := by
    change Flat (Limits.pullback.fst (f i).left (f j).left)
    infer_instance
  exact labelled_isStackFor.{u, v, w} f P (fun i ↦ ha (f i))
    (fun i j ↦ (@ha _ _ (Over.coverOverlap f i j).val.1 (hproj i j)).epi_of_iso)
    (hq _) (fun _ ↦ hq _)
    (fun _ ↦ hs _) hf (detect f hf)

end AlgebraicGeometry.Scheme.Modules.Filtration
