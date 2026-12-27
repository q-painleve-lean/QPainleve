/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import TauCeti.AlgebraicGeometry.IdealSheaf.IsoLocus

public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Disjoint
public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

/-!
# Exceptional curves disjoint from a contraction

An exceptional curve with closed image in the isomorphism locus of a morphism descends
to an exceptional curve with the same conormal bundle. For a contraction of one
exceptional curve, the other members of a disjoint configuration therefore remain
exceptional and pairwise disjoint. A subsequent contraction has the union of the two
centres and retains the scheme-theoretic fibres over previously contracted points.

This allows the single-curve contraction of the
[Stacks Project, Lemma 54.16.9](https://stacks.math.columbia.edu/tag/0C2N)
to be iterated on disjoint configurations.
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} {E : X.IdealSheafData}

namespace IsExceptionalCurveOfFirstKind

/-- A pairwise disjoint family of exceptional curves avoiding the inverse image of
the centre descends along a universally closed morphism. The images are pairwise
disjoint and their scheme-theoretic inverse images recover the given curves. -/
theorem map_pairwise_disjoint_of_disjoint_centre (f : X ⟶ Y) [UniversallyClosed f]
    {ι : Type*} (C : ι → X.IdealSheafData) (hC : ∀ i, (C i).IsExceptionalCurveOfFirstKind)
    (h : ∀ i, Disjoint ((C i).support : Set X) (f ⁻¹' f.centre))
    (hd : Pairwise fun i j ↦ Disjoint ((C i).support : Set X) (C j).support) :
    (∀ i, ((C i).map f).IsExceptionalCurveOfFirstKind ∧ ((C i).map f).comap f = C i) ∧
      Pairwise fun i j ↦ Disjoint (((C i).map f).support : Set Y) ((C j).map f).support :=
  ⟨fun i ↦ ⟨(hC i).map_of_disjoint_centre f (h i), (C i).comap_map_of_disjoint_centre f (h i)⟩,
    fun i j hij ↦ (C i).disjoint_support_map (C j) f (h i) (h j) (hd hij)⟩

/-- Contracting one member of a pairwise disjoint configuration preserves the remaining
configuration, with the original scheme-theoretic pullbacks at all surviving labels. -/
theorem map_pairwise_disjoint_of_contraction {ι : Type*} (C : ι → X.IdealSheafData) (i₀ : ι)
    (hC : ∀ i, (C i).IsExceptionalCurveOfFirstKind) (f : X ⟶ Y) [IsModification f] {p : Y}
    (hc : f.centre = {p}) (hF : (Y.fromSpecResidueField p).ker.comap f = C i₀)
    (hpair : Pairwise fun i j ↦ Disjoint ((C i).support : Set X) (C j).support) :
    let C' (i : {i // i ≠ i₀}) := (C i).map f
    (∀ i, (C' i).IsExceptionalCurveOfFirstKind ∧ (C' i).comap f = C i ∧
      p ∉ (C' i).support) ∧
    Pairwise fun i j ↦ Disjoint ((C' i).support : Set Y) (C' j).support := by
  have hd (i : {i // i ≠ i₀}) : Disjoint ((C i).support : Set X) (f ⁻¹' f.centre) := by
    have : Disjoint ((C i).support : Set X) (C i₀).support := hpair i.property
    rwa [← hF, support_comap, Closeds.coe_preimage,
      Scheme.support_ker_fromSpecResidueField_of_isClosed (hc ▸ f.isClosed_centre), ← hc] at this
  obtain ⟨hm, hp⟩ := map_pairwise_disjoint_of_disjoint_centre f
    (fun i : {i // i ≠ i₀} ↦ C i) (fun i ↦ hC i) hd (hpair.comp_of_injective Subtype.val_injective)
  exact ⟨fun i ↦ ⟨(hm i).1, (hm i).2,
    fun h ↦ Set.disjoint_left.mp ((C i).disjoint_support_map_centre f (hd i)) h (hc ▸ rfl)⟩, hp⟩

end IsExceptionalCurveOfFirstKind

/-- A further contraction of the image of a closed subscheme disjoint from the exceptional locus
adds one point to the centre and preserves all previous scheme-theoretic fibres over closed
points. The new fibre pulls back to the original subscheme on the source of the composite. -/
theorem comp_of_disjoint_contraction (f : X ⟶ Y) [IsModification f] [IsReduced Y]
    (hd : Disjoint (E.support : Set X) (f ⁻¹' f.centre))
    {Z : Scheme.{u}} (g : Y ⟶ Z) [IsModification g] {q : Z}
    (hg : g.centre = {q}) (hF : (Z.fromSpecResidueField q).ker.comap g = E.map f) :
    (f ≫ g).centre = insert q (g '' f.centre) ∧
      q ∉ g '' f.centre ∧ Set.InjOn g f.centre ∧
      (Z.fromSpecResidueField q).ker.comap (f ≫ g) = E ∧
      ∀ p ∈ f.centre, IsClosed ({p} : Set Y) → IsClosed ({g p} : Set Z) ∧
        (Z.fromSpecResidueField (g p)).ker.comap (f ≫ g) =
          (Y.fromSpecResidueField p).ker.comap f := by
  have hE' := E.comap_map_of_disjoint_centre f hd
  have hU : ((E.map f).support : Set Y) ⊆ f.isoLocus := by
    rw [← f.compl_centre]
    exact (E.disjoint_support_map_centre f hd).subset_compl_right
  have hq : IsClosed ({q} : Set Z) := hg ▸ g.isClosed_centre
  have hpre : ((E.map f).support : Set Y) = g ⁻¹' {q} := by
    rw [← hF, support_comap, Closeds.coe_preimage,
      Scheme.support_ker_fromSpecResidueField_of_isClosed hq]
  have haway {p : Y} (hp : p ∈ f.centre) : g p ∈ (g.isoLocus : Set Z) := by
    rw [← g.compl_centre, hg, Set.mem_compl_iff]
    intro hpq
    have hpE : p ∈ ((E.map f).support : Set Y) := hpre.symm ▸ hpq
    have := hU hpE
    rw [← f.compl_centre] at this
    exact this hp
  refine ⟨?_, ?_, fun _ hp _ hp' ↦ g.injOn_preimage_isoLocus
    (haway hp) (haway hp'), ?_, ?_⟩
  · rw [f.centre_comp g, hg, Set.singleton_union]
  · rintro ⟨p, hp, rfl⟩
    have := haway hp
    rw [← g.compl_centre, hg] at this
    exact this (Set.mem_singleton (g p))
  · rw [comap_comp, hF, hE']
  · intro p hp hpclosed
    have hclosed : IsClosed ({g p} : Set Z) := by
      simpa only [Set.image_singleton] using g.isClosedMap {p} hpclosed
    exact ⟨hclosed, by
      rw [comap_comp, g.comap_ker_fromSpecResidueField_of_mem_isoLocus hclosed (haway hp)]⟩

end AlgebraicGeometry.Scheme.IdealSheafData
