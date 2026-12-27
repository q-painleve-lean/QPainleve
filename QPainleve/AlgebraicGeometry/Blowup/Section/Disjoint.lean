/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Disjoint
public import TauCeti.AlgebraicGeometry.Blowup.Section.Basic

import QPainleve.AlgebraicGeometry.IdealSheaf.ClosedImmersion
import QPainleve.AlgebraicGeometry.IdealSheaf.Product
import QPainleve.AlgebraicGeometry.Morphisms.Pullback.IsoLocus
import TauCeti.AlgebraicGeometry.Blowup.Composition
import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-!
# Simultaneous blowups of disjoint sections

Blowing up the product of the ideals of disjoint sections of a smooth family
commutes with arbitrary changes of base and preserves the relative dimension.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X S : Scheme.{u}} (I : X.IdealSheafData)

private theorem exists_section_on_blowup {f : X ⟶ S} (s : S ⟶ X) [IsClosedImmersion s]
    (hs : s ≫ f = 𝟙 S)
    (hd : Disjoint (I.support : Set X) (Set.range s)) :
    ∃ (s' : S ⟶ I.blowup) (_ : IsClosedImmersion s'),
      s' ≫ I.blowupToBase ≫ f = 𝟙 S ∧ s'.ker = s.ker.comap I.blowupToBase := by
  have ha : Set.range s ⊆ I.blowupToBase.isoLocus :=
    hd.symm.subset_compl_right.trans
      (I.blowupToBase.le_isoLocus_iff.mpr I.isIso_blowupToBase_restrict_compl_support)
  obtain ⟨t, hp⟩ := I.blowupToBase.exists_isPullback_id_of_range_subset_isoLocus s ha
  have ht : t ≫ I.blowupToBase = s := by simpa using hp.w
  have : IsClosedImmersion t := MorphismProperty.of_isPullback hp.flip inferInstance
  exact ⟨t, ‹_›, by rw [← Category.assoc, ht, hs], ker_eq_comap_of_isPullback _ hp⟩

/-- Adding a section disjoint from the previous center preserves relative
smoothness and dimension of the blowup family. -/
theorem smoothOfRelativeDimension_blowupToBase_mul_ker_comp
    (f : X ⟶ S) {d : ℕ} [SmoothOfRelativeDimension d (I.blowupToBase ≫ f)]
    (s : S ⟶ X) [IsClosedImmersion s] (hs : s ≫ f = 𝟙 S)
    (hd : Disjoint (I.support : Set X) (Set.range s)) :
    SmoothOfRelativeDimension d ((I * s.ker).blowupToBase ≫ f) := by
  obtain ⟨t, hcl, ht, hker⟩ := I.exists_section_on_blowup s hs hd
  have he : s.ker.comap I.blowupToBase = (⊤ : I.blowup.IdealSheafData) * t.ker := by
    rw [← one_eq_top, one_mul, hker]
  let e := blowupCompIso (isEffectiveCartier_top _) he
  have he' : e.hom ≫ (I * s.ker).blowupToBase = t.ker.blowupToBase ≫ I.blowupToBase :=
    by rw [blowupCompIso_hom, blowupCompHom_blowupToBase]
  have := t.smoothOfRelativeDimension_blowupToBase_comp_of_comp_eq_id (d := d) (f := _ ≫ f) ht
  rw [← Iso.inv_hom_id_assoc e (I * s.ker).blowupToBase, he', Category.assoc, Category.assoc]
  simpa only [zero_add] using
    smoothOfRelativeDimension_comp 0 d e.inv (t.ker.blowupToBase ≫ I.blowupToBase ≫ f)

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S : Scheme.{u}} {ι : Type*} {f : X ⟶ S}
  (s : ι → (S ⟶ X)) (t : Finset ι) (hs : ∀ i ∈ t, s i ≫ f = 𝟙 S)
  (hcl : ∀ i ∈ t, IsClosedImmersion (s i))
  (hd : (t : Set ι).Pairwise fun i j ↦ Disjoint (Set.range (s i)) (Set.range (s j)))

include hs hcl hd

/-- The simultaneous blowup of a smooth family along finitely many
disjoint closed sections is smooth of the original relative dimension. -/
theorem smoothOfRelativeDimension_blowupToBase_prod_ker_comp
    {d : ℕ} [SmoothOfRelativeDimension d f] :
    SmoothOfRelativeDimension d ((∏ i ∈ t, (s i).ker).blowupToBase ≫ f) := by
  classical
  replace hd := pairwiseDisjoint_support_ker s t hcl hd
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top]
    have := (Scheme.IdealSheafData.isEffectiveCartier_top X).isIso_blowupToBase
    simpa only [zero_add] using smoothOfRelativeDimension_comp 0 d
      (⊤ : X.IdealSheafData).blowupToBase f
  | @insert a t ha ih =>
    have ia := Finset.mem_insert_self a t
    have sub := Finset.coe_subset.mpr (Finset.subset_insert a t)
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem (Finset.mem_coe.not.mpr ha)] at hd
    have := ih (fun i hi ↦ hs i (sub hi)) (fun i hi ↦ hcl i (sub hi)) hd.1
    have := hcl a ia
    rw [Finset.prod_insert ha, mul_comm]
    apply Scheme.IdealSheafData.smoothOfRelativeDimension_blowupToBase_mul_ker_comp
      _ f _ (hs a ia)
    symm
    rw [← (s a).isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker]
    exact Scheme.IdealSheafData.disjoint_support_prod_of_forall _ (fun i ↦ (s i).ker) hd.2

/-- The simultaneous blowup of disjoint closed sections in a smooth family
commutes with arbitrary changes of the parameter scheme. -/
theorem isIso_blowupBaseChangeHom_prod_ker [Smooth f]
    {T : Scheme.{u}} (g : T ⟶ S) :
    let I := ∏ i ∈ t, (s i).ker
    IsIso (I.blowupBaseChangeHom (pullback.fst f g)) := by
  let I := ∏ i ∈ t, (s i).ker
  let e := pullback.fst f g
  have hp : IsPullback (I.comap e).blowupToBase (I.blowupMap e) e I.blowupToBase := by
    refine Scheme.IdealSheafData.isPullback_blowupMap_prod_of_pairwise_disjoint
      (fun i ↦ (s i).ker) (t := t) (pairwiseDisjoint_support_ker s t hcl hd) e ?_
    intro i hi
    have := hcl i hi
    exact Scheme.Hom.isPullback_blowupMap_ker_of_comp_eq_id (f := f) (s i) (hs i hi) g
  exact (I.isIso_blowupBaseChangeHom_iff_isPullback e).mpr hp

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.SplitEpi

open AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X S T : Scheme.{u}} {f : X ⟶ S} [Smooth f]

/-- The simultaneous blowup of the pulled-back sections is the base change
of the simultaneous blowup over the original parameter scheme. -/
theorem isPullback_blowupToBase_comp_prod_ker_pullback_section
    {ι : Type*} (h : ι → SplitEpi f) [∀ i, IsClosedImmersion (h i).section_]
    (t : Finset ι) (hd : (t : Set ι).Pairwise fun i j ↦
      Disjoint (Set.range (h i).section_) (Set.range (h j).section_))
    (g : T ⟶ S) :
    let I := ∏ i ∈ t, (h i).section_.ker
    let J := ∏ i ∈ t, ((h i).pullback g).section_.ker
    IsPullback (J.blowupToBase ≫ pullback.snd f g)
      (I.blowupMapOfEq (prod_ker_pullback_section t h g))
      g (I.blowupToBase ≫ f) := by
  intro I J
  have : IsIso (I.blowupBaseChangeHom (pullback.fst f g)) :=
    Scheme.Hom.isIso_blowupBaseChangeHom_prod_ker (fun i ↦ (h i).section_) t
      (fun i _ ↦ (h i).id) (fun i _ ↦ inferInstance) hd g
  exact (I.isPullback_blowupMapOfEq_of_isIso (prod_ker_pullback_section t h g)).paste_horiz
    (IsPullback.of_hasPullback f g).flip

end CategoryTheory.SplitEpi
