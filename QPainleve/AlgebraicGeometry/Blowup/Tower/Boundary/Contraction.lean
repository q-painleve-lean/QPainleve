/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.StrictTransform.Contraction
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Complexity
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Centres.Basic
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Ramification

import QPainleve.AlgebraicGeometry.Blowup.Descent
import QPainleve.AlgebraicGeometry.Blowup.Isomorphism
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.AlgebraicGeometry.Modules.Differentials.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

/-!
# Internal blowdown towers of anticanonical pairs

A point blowup tower with distinct projected centers restricts to an isomorphism
from a nodal anticanonical boundary omitting the exceptional curves onto its
schematic image. The image is again nodal and anticanonical, and the projected
centers lie in its smooth locus. The total boundary transform multiplies the
strict boundary ideal by the ramification ideal of the tower.

This is the contraction of an exceptional configuration in the proof of
[Gross, Hacking and Keel, Theorem 1.8](https://arxiv.org/html/1211.6367v5#S2).
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData LineBundleClass

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower

open QPainleve

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}

private theorem omits_prefix_fibers {I B : Y.IdealSheafData} {A : I.blowup.IdealSheafData}
    (hT : IsClosedPointTower X (T.snoc I)) (hinj : Function.Injective hT.baseCenter)
    [IsLocallyNoetherian X]
    (e : A.subscheme ≅ B.subscheme)
    (he : e.hom ≫ B.subschemeι = A.subschemeι ≫ I.blowupToBase)
    (hA : ∀ j, ¬ ((X.fromSpecResidueField (hT.baseCenter j)).ker.comap
      (T.snoc I).toBase).support ≤ A.support) (j : Fin n) :
    ¬ ((X.fromSpecResidueField ((snoc_iff.mp hT).1.baseCenter j)).ker.comap T.toBase).support ≤
      B.support := by
  obtain ⟨hU, p, hp, hI⟩ := snoc_iff.mp hT
  have hcenter : (I.support : Set Y) = {p} :=
    (congrArg (fun J : Y.IdealSheafData ↦ (J.support : Set Y)) hI).trans
      (Y.support_ker_fromSpecResidueField_of_isClosed hp)
  have havoid := baseCenter_last_notMem_range hT hinj
  rw [baseCenter_snoc_last, hT.lastCenter_eq p hp hI] at havoid
  have hne : hU.baseCenter j ≠ T.toBase p := fun h ↦ havoid ⟨j, h⟩
  let J := (X.fromSpecResidueField (hU.baseCenter j)).ker
  have hJ : (J.support : Set X) = {hU.baseCenter j} :=
    X.support_ker_fromSpecResidueField_of_isClosed (hU.isClosed_baseCenter j)
  intro hsub
  apply hA j.castSucc
  rw [baseCenter_snoc_castSucc, toBase_snoc, comap_comp]
  intro x hx
  have hy : I.blowupToBase x ∈ (J.comap T.toBase).support := by
    simpa only [← SetLike.mem_coe, support_comap, Closeds.coe_preimage, Set.mem_preimage] using hx
  have hrange : I.blowupToBase x ∈ Set.range B.subschemeι := by
    rw [B.range_subschemeι]
    exact hsub hy
  obtain ⟨b, hb⟩ := hrange
  have hround : e.hom (e.inv b) = b := by simp
  have hab : I.blowupToBase (A.subschemeι (e.inv b)) = I.blowupToBase x := by
    rw [← Scheme.Hom.comp_apply, ← he, Scheme.Hom.comp_apply, hround, hb]
  have hmiss : I.blowupToBase x ∉ (I.support : Set Y) := by
    rw [← SetLike.mem_coe, support_comap, Closeds.coe_preimage, Set.mem_preimage, hJ,
      Set.mem_singleton_iff] at hy
    rw [hcenter, Set.mem_singleton_iff]
    exact fun h ↦ hne (hy.symm.trans (congrArg T.toBase h))
  have hmiss' : I.blowupToBase (A.subschemeι (e.inv b)) ∉ (I.support : Set Y) := hab.symm ▸ hmiss
  have hx' := I.injOn_blowupToBase_compl_support hmiss' hmiss hab
  rw [← hx']
  rw [← SetLike.mem_coe, ← A.range_subschemeι]
  exact Set.mem_range_self (e.inv b)

variable (k : Type u) [Field k] [PerfectField k] [IsIntegral X] [IsNoetherian X]
  [X.Over (Spec (.of k))] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

local notation "S" => Spec (CommRingCat.of k)
local notation "s" => (X ↘ S)
local notation "K(" Z ")" => mk (Scheme.canonicalBundle k Z 2)

private theorem internalBlowdown_snoc {I : Y.IdealSheafData}
    (hT : IsClosedPointTower X T) (p : Y) (hp : IsClosed ({p} : Set Y))
    (hI : I = (Y.fromSpecResidueField p).ker) {B : I.blowup.IdealSheafData}
    (hB : B.IsEffectiveCartier) (hlast : ¬ (I.comap I.blowupToBase).support ≤ B.support)
    (hN : AtWorstNodalOfRelativeDimensionOne (B.subschemeι ≫ (T.snoc I).toBase ≫ s)) :
    let : I.blowup.Over S := ⟨(T.snoc I).toBase ≫ s⟩
    let : SmoothOfRelativeDimension 2 (I.blowup ↘ S) :=
      (hT.snoc p hp hI).smoothOfRelativeDimension s
    mk hB.toInvertibleSheaf = K(I.blowup) →
    let : Y.Over S := ⟨T.toBase ≫ s⟩
    let : SmoothOfRelativeDimension 2 (Y ↘ S) := hT.smoothOfRelativeDimension s
    let D := B.map I.blowupToBase
    ∃ hD : D.IsEffectiveCartier, mk hD.toInvertibleSheaf = K(Y) ∧
      ∃ hnodal : AtWorstNodalOfRelativeDimensionOne (D.subschemeι ≫ T.toBase ≫ s),
        D.comap I.blowupToBase = B * I.comap I.blowupToBase ∧
        (let : LocallyOfFinitePresentation (D.subschemeι ≫ T.toBase ≫ s) :=
          hnodal.syntomic.locallyOfFinitePresentation
         ∃ q : D.subscheme, D.subschemeι q = p ∧
           q ∈ (D.subschemeι ≫ T.toBase ≫ s).smoothLocus) ∧
        ∃ e : B.subscheme ≅ D.subscheme, e.hom ≫ D.subschemeι = B.subschemeι ≫ I.blowupToBase := by
  let J := vanishingIdeal (Closeds.mk (closure ({p} : Set Y)) isClosed_closure)
  have hJ : J = I := (hI.trans (Y.ker_fromSpecResidueField_eq_vanishingIdeal p)).symm
  let a : J.blowup ≅ I.blowup := blowupIso (Iso.refl Y) (hJ.trans (comap_id I).symm)
  have ha : a.hom ≫ I.blowupToBase = J.blowupToBase := by simp [a]
  let : Y.Over S := ⟨T.toBase ≫ s⟩
  let : I.blowup.Over S := ⟨(T.snoc I).toBase ≫ s⟩
  have : SmoothOfRelativeDimension 2 (Y ↘ S) := hT.smoothOfRelativeDimension s
  have : SmoothOfRelativeDimension 2 (I.blowup ↘ S) := (hT.snoc p hp hI).smoothOfRelativeDimension s
  have : IsIntegral Y := hT.isIntegral (s)
  have : IsNoetherian Y := T.isNoetherian
  have hf : I.blowupToBase ≫ (T.toBase ≫ s) = (T.snoc I).toBase ≫ s := by
    rw [toBase_snoc, Category.assoc]
  have : I.blowupToBase.IsOver S := ⟨hf⟩
  dsimp only
  intro hcan
  obtain ⟨hD, hcanD, hnd, -, htotal, -, hpoint, e, he⟩ :=
    hB.internalBlowdown_of_anticanonical_of_blowupIso k hp I.blowupToBase a ha
      (hJ.symm ▸ hlast) hN hcan
  have hfactor : J.comap I.blowupToBase = I.comap I.blowupToBase :=
    congrArg (fun L : Y.IdealSheafData ↦ L.comap I.blowupToBase) hJ
  exact ⟨hD, hcanD, hnd, htotal.trans (congrArg (B * ·) hfactor), hpoint, e, he⟩

/-- Contract a nodal anticanonical boundary along a specified closed-point tower
with distinct projected centers. When the boundary omits each exceptional fiber,
its schematic image is a nodal anticanonical divisor and the restriction of the
projection is an isomorphism. All projected centers are smooth points of the image,
and the total boundary transform has the ramification ideal as its exceptional factor. -/
theorem internalBlowdown_tower_of_anticanonical (hT : IsClosedPointTower X T)
    (hinj : Function.Injective hT.baseCenter) {B : Y.IdealSheafData}
    (hB : B.IsEffectiveCartier)
    (homit : ∀ j, ¬ ((X.fromSpecResidueField (hT.baseCenter j)).ker.comap T.toBase).support ≤
      B.support)
    (hnodal : AtWorstNodalOfRelativeDimensionOne (B.subschemeι ≫ T.toBase ≫ s)) :
    let : Y.Over S := ⟨T.toBase ≫ s⟩
    let : SmoothOfRelativeDimension 2 (Y ↘ S) := hT.smoothOfRelativeDimension s
    mk hB.toInvertibleSheaf = K(Y) →
    let D := B.map T.toBase
    ∃ hD : D.IsEffectiveCartier, mk hD.toInvertibleSheaf = K(X) ∧
      ∃ hN : AtWorstNodalOfRelativeDimensionOne (D.subschemeι ≫ s),
        D.comap T.toBase = B * hT.ramificationIdealSheafToBase k ∧
        (let : LocallyOfFinitePresentation (D.subschemeι ≫ s) :=
          hN.syntomic.locallyOfFinitePresentation
         ∀ j, ∃ q : D.subscheme, D.subschemeι q = hT.baseCenter j ∧
           q ∈ (D.subschemeι ≫ s).smoothLocus) ∧
        ∃ e : B.subscheme ≅ D.subscheme, e.hom ≫ D.subschemeι = B.subschemeι ≫ T.toBase := by
  induction hT with
  | nil =>
    dsimp only
    intro hcan
    have hmap : B.map (BlowupTower.nil (X := X)).toBase = B := by rw [toBase_nil, map_id]
    rw [hmap]
    refine ⟨hB, ?_, ?_, ?_, fun i ↦ i.elim0, Iso.refl _, ?_⟩
    · have hbase : (BlowupTower.nil (X := X)).toBase ≫ s = s := by
        rw [toBase_nil, Category.id_comp]
      have hclass (f : X ⟶ S) (hf : f = s) (hs : SmoothOfRelativeDimension 2 f) :
          @Scheme.canonicalBundle k _ X ⟨f⟩ 2 hs = Scheme.canonicalBundle k X 2 := by
        subst f
        rfl
      rw [hclass _ hbase (IsClosedPointTower.nil.smoothOfRelativeDimension s)] at hcan
      exact hcan
    · simpa only [toBase_nil, Category.id_comp] using hnodal
    · rw [toBase_nil, comap_id, ramificationIdealSheafToBase_nil, mul_top]
    · rw [Iso.refl_hom, toBase_nil, Category.id_comp, Category.comp_id]
  | @snoc m W U I hU p hp hI ih =>
    let hT := hU.snoc p hp hI
    have hlast := homit (Fin.last m)
    rw [← SetLike.coe_subset_coe, support_comap_baseCenter_snoc_last hT hinj] at hlast
    rw [SetLike.coe_subset_coe] at hlast
    dsimp only
    intro hcan
    obtain ⟨hD, hcanD, hnd, htotal, ⟨q, hq, hqs⟩, e, he⟩ :=
      internalBlowdown_snoc k hU p hp hI hB hlast hnodal hcan
    have hinj' : Function.Injective hU.baseCenter := by
      intro a b hab
      exact Fin.castSucc_injective _ (hinj (by simpa only [baseCenter_snoc_castSucc] using hab))
    obtain ⟨hC, hcanC, hnc, hc, hpoints, d, hd⟩ :=
      ih hinj' hD (omits_prefix_fibers hT hinj e he homit) hnd hcanD
    have hcmap : B.map (U.snoc I).toBase = (B.map I.blowupToBase).map U.toBase := by
      rw [toBase_snoc, map_comp]
    rw [hcmap]
    refine ⟨hC, hcanC, hnc, ?_, ?_, e ≪≫ d, ?_⟩
    · rw [toBase_snoc, comap_comp, hc, comap_mul, htotal,
        ramificationIdealSheafToBase_snoc, mul_assoc]
    · refine Fin.lastCases ?_ (fun j ↦ ?_)
      · refine ⟨d.hom q, ?_, ?_⟩
        · rw [← Scheme.Hom.comp_apply, hd, Scheme.Hom.comp_apply, hq,
            baseCenter_snoc_last, lastCenter_eq hT p hp hI]
        · have := hnc.syntomic.locallyOfFinitePresentation
          rw [← Scheme.Hom.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq,
            Scheme.Hom.mem_smoothLocus, ← Category.assoc, hd, Category.assoc]
          have := hnd.syntomic.locallyOfFinitePresentation
          exact Scheme.Hom.mem_smoothLocus.mp hqs
      · simpa only [baseCenter_snoc_castSucc] using hpoints j
    · rw [Iso.trans_hom, Category.assoc, hd, ← Category.assoc, he, Category.assoc, toBase_snoc]

/-- An internal blowdown given by a point tower up to isomorphism descends the
boundary of the original surface to its schematic image. The projection identifies
the two boundary schemes, the images of the centers are smooth, and the total
transform and complexity are computed in the specified tower. -/
theorem internalBlowdown_tower_of_anticanonical_of_iso
    (hT : IsClosedPointTower X T) (hinj : Function.Injective hT.baseCenter)
    {Z : Scheme.{u}} [Z.Over S] [SmoothOfRelativeDimension 2 (Z ↘ S)]
    (a : Z ≅ Y) (ha : (a.hom ≫ T.toBase).IsOver S)
    {B : Z.IdealSheafData} (hB : B.IsEffectiveCartier)
    (homit : ∀ j, ¬ ((X.fromSpecResidueField (hT.baseCenter j)).ker.comap
      T.toBase).support ≤ (B.comap a.inv).support)
    (hnodal : AtWorstNodalOfRelativeDimensionOne (B.subschemeι ≫ (Z ↘ S)))
    (hcan : mk hB.toInvertibleSheaf = K(Z)) :
    let f := a.hom ≫ T.toBase
    let D := B.map f
    ∃ hD : D.IsEffectiveCartier, mk hD.toInvertibleSheaf = K(X) ∧
      ∃ hN : AtWorstNodalOfRelativeDimensionOne (D.subschemeι ≫ s),
        D.comap f = B * (hT.ramificationIdealSheafToBase k).comap a.hom ∧
        (let : LocallyOfFinitePresentation (D.subschemeι ≫ s) :=
          hN.syntomic.locallyOfFinitePresentation
         ∀ j, ∃ q : D.subscheme, D.subschemeι q = hT.baseCenter j ∧
           q ∈ (D.subschemeι ≫ s).smoothLocus) ∧
        (∀ q, B.HasBoundaryComplexity (q + n) ↔ D.HasBoundaryComplexity q) ∧
        ∃ e : B.subscheme ≅ D.subscheme, e.hom ≫ D.subschemeι = B.subschemeι ≫ f := by
  let : Y.Over S := ⟨T.toBase ≫ s⟩
  let : SmoothOfRelativeDimension 2 (Y ↘ S) := hT.smoothOfRelativeDimension s
  let : (a.hom ≫ T.toBase).IsOver S := ha
  have hover : a.inv ≫ (Z ↘ S) = T.toBase ≫ s := by
    rw [← comp_over (a.hom ≫ T.toBase) S, ← Category.assoc, Iso.inv_hom_id_assoc]
  have : a.inv.IsOver S := ⟨hover⟩
  let B' := B.comap a.inv
  have hB' : B'.IsEffectiveCartier := hB.comap a.inv
  obtain ⟨d, hd⟩ := IsClosedImmersion.exists_iso_of_comap_ker a.symm B'.subschemeι B.subschemeι
    (by rw [B.ker_subschemeι]; exact B'.ker_subschemeι.symm)
  simp only [Iso.symm_hom] at hd
  have hN' := hnodal.comp_of_etale d.hom
  rw [← Category.assoc, hd, Category.assoc, hover] at hN'
  have hK' : mk hB'.toInvertibleSheaf = K(Y) := by
    rw [← hB.pullback_mk_toInvertibleSheaf hB', hcan, pullback_mk, mk_pullback_canonicalBundle]
  obtain ⟨hD, hK, hN, ht, hp, e, he⟩ :=
    hT.internalBlowdown_tower_of_anticanonical k hinj hB' homit hN' hK'
  have hd' : d.inv ≫ B'.subschemeι = B.subschemeι ≫ a.hom := by
    apply (cancel_mono a.inv).mp
    rw [Category.assoc, ← hd, Iso.inv_hom_id_assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hπ : d.inv ≫ B'.subschemeι ≫ T.toBase = B.subschemeι ≫ a.hom ≫ T.toBase := by
    rw [← Category.assoc, hd', Category.assoc]
  have hmap : B'.map T.toBase = B.map (a.hom ≫ T.toBase) := by
    rw [map, ← Scheme.Hom.ker_comp_of_isIso d.inv, hπ, map]
  have : Smooth s := SmoothOfRelativeDimension.smooth 2 _
  have : IsRegular X := IsRegular.of_smooth s
  have hq := (hT.isRegularPointTower s).hasBoundaryComplexity_iff_of_subschemeIso hD hB' e he
  dsimp only
  rw [← hmap]
  rw [show B'.HasBoundaryComplexity = _ from hasBoundaryComplexity_comap_iso a.symm B] at hq
  refine ⟨hD, hK, hN, ?_, hp, hq, d.symm ≪≫ e, ?_⟩
  · simpa only [comap_mul, ← comap_comp, B', Iso.hom_inv_id, comap_id] using
      congrArg (·.comap a.hom) ht
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, he, hπ]

end TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower
