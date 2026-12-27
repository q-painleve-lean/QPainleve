/-
Copyright (c) 2026 Yuma Mizuno. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuma Mizuno
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.Blowup.Product

import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import QPainleve.AlgebraicGeometry.IdealSheaf.Product
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Blowup.Composition
import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-!
# Blowups at disjoint centers

Blowing up two disjoint closed subschemes, taking the scheme-theoretic inverse image
of the second center after the first blowup, gives the fiber product of the two original
blowups. Thus either order gives the same scheme with its projections to the two
one-step blowups. Their fiber product also identifies the blowup of the product
ideal. The Cartier criterion for compatibility with base change passes from each
factor to the product by comparing over these disjoint supports.

The proof uses Tau Ceti's `Scheme.IdealSheafData.blowupLift` and
`Scheme.IdealSheafData.isIso_blowupToBase_restrict_compl_support` for the
universal property and the isomorphism away from the center
(Stacks Project, Tags 0806 and 02OS).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

/-- A closed point away from a blowup center pulls back to a reduced closed point. -/
theorem exists_comap_ker_fromSpecResidueField_blowupToBase (J : X.IdealSheafData)
    {p : X} (hp : IsClosed ({p} : Set X)) (h : p ∉ J.support) :
    ∃ q : J.blowup, IsClosed ({q} : Set J.blowup) ∧ J.blowupToBase q = p ∧
      (X.fromSpecResidueField p).ker.comap J.blowupToBase = (J.blowup.fromSpecResidueField q).ker :=
  J.blowupToBase.exists_comap_ker_fromSpecResidueField_of_isIso_morphismRestrict p hp
    J.support.compl
    (by simpa only [← SetLike.mem_coe, Closeds.coe_compl, Set.mem_compl_iff] using h)

variable (I J : X.IdealSheafData)

/-- If the centers are disjoint, blowing up the inverse image of the first center on
the blowup of the second is the fiber product of their blowups over the original scheme. -/
theorem isPullback_blowupMap_of_disjoint
    (h : Disjoint (I.support : Set X) (J.support : Set X)) :
    IsPullback (I.comap J.blowupToBase).blowupToBase (I.blowupMap J.blowupToBase)
      J.blowupToBase I.blowupToBase := by
  refine I.isPullback_blowupMap_of_support_subset_isoLocus J.blowupToBase ?_
  have hIJ : (I.support : Set X) ⊆ J.support.compl := fun _ hx ↦ Set.disjoint_left.mp h hx
  exact hIJ.trans
    (J.blowupToBase.le_isoLocus_iff.mpr J.isIso_blowupToBase_restrict_compl_support)

/-- The canonical interchange of the two orders of blowup at disjoint centers. -/
def blowupCommOfDisjoint (h : Disjoint (I.support : Set X) (J.support : Set X)) :
    (J.comap I.blowupToBase).blowup ≅ (I.comap J.blowupToBase).blowup :=
  (J.isPullback_blowupMap_of_disjoint I h.symm).isoIsPullback _ _
    (I.isPullback_blowupMap_of_disjoint J h).flip

/-- The interchange preserves the projection to the blowup of the first center. -/
@[reassoc (attr := simp)]
theorem blowupCommOfDisjoint_hom_blowupMap
    (h : Disjoint (I.support : Set X) (J.support : Set X)) :
    (I.blowupCommOfDisjoint J h).hom ≫ I.blowupMap J.blowupToBase =
      (J.comap I.blowupToBase).blowupToBase := by
  simp [blowupCommOfDisjoint]

/-- The interchange preserves the projection to the blowup of the second center. -/
@[reassoc (attr := simp)]
theorem blowupCommOfDisjoint_hom_blowupToBase
    (h : Disjoint (I.support : Set X) (J.support : Set X)) :
    (I.blowupCommOfDisjoint J h).hom ≫ (I.comap J.blowupToBase).blowupToBase =
      J.blowupMap I.blowupToBase := by
  simp [blowupCommOfDisjoint]

/-- The blowup of the product of two disjoint center ideals is the fiber product
of their two blowups over the original scheme. -/
theorem isPullback_blowupMulFst_of_disjoint
    (hd : Disjoint (I.support : Set X) (J.support : Set X)) :
    IsPullback (I.blowupMulFst J) (I.blowupMulSnd J) I.blowupToBase J.blowupToBase := by
  let L := J.comap I.blowupToBase
  have he : J.comap I.blowupToBase = (⊤ : I.blowup.IdealSheafData) * L := by
    rw [← one_eq_top, one_mul]
  let e := blowupCompIso (isEffectiveCartier_top _) he
  have hp := J.isPullback_blowupMap_of_disjoint I hd.symm
  have heq : e.hom ≫ I.blowupMulSnd J = J.blowupMap I.blowupToBase := by
    apply J.eq_blowupMap I.blowupToBase
    rw [Category.assoc, blowupMulSnd_blowupToBase, blowupCompIso_hom,
      blowupCompHom_blowupToBase]
  have hf : e.hom ≫ I.blowupMulFst J = L.blowupToBase := by
    rw [blowupCompIso_hom, blowupCompHom_blowupMulFst]
  exact hp.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simpa using hf.symm) (by simpa using heq.symm) (by simp) (by simp)

private theorem isEffectiveCartier_comap_comap_mul_fst
    (hd : Disjoint (I.support : Set X) (J.support : Set X)) (g : Y ⟶ X)
    (hi : IsPullback (I.comap g).blowupToBase (I.blowupMap g) g I.blowupToBase) :
    ((I.comap g).comap (pullback.fst g (I * J).blowupToBase)).IsEffectiveCartier := by
  let a := pullback.fst g (I * J).blowupToBase
  let b := pullback.snd g (I * J).blowupToBase
  have hw : a ≫ g = b ≫ (I * J).blowupToBase := pullback.condition
  have ha : a ≫ g = (b ≫ I.blowupMulFst J) ≫ I.blowupToBase := by
    rw [hw, Category.assoc, blowupMulFst_blowupToBase]
  let v := hi.lift a (b ≫ I.blowupMulFst J) ha
  have hv : IsPullback v b (I.blowupMap g) (I.blowupMulFst J) := by
    refine IsPullback.of_right ?_ (hi.lift_snd _ _ ha) hi
    rw [show v ≫ (I.comap g).blowupToBase = a from hi.lift_fst _ _ ha,
      blowupMulFst_blowupToBase]
    exact .of_hasPullback _ _
  change ((I.comap g).comap a).IsEffectiveCartier
  rw [← show v ≫ (I.comap g).blowupToBase = a from hi.lift_fst _ _ ha, comap_comp]
  apply (I.comap g).isEffectiveCartier_comap_blowupToBase.comap_of_support_subset_isoLocus
  apply Set.Subset.trans _ (Scheme.Hom.preimage_isoLocus_le_of_isPullback _ hv)
  rw [← comap_comp, hi.w, comap_comp, support_comap, TopologicalSpace.Closeds.coe_preimage,
    Scheme.Hom.coe_preimage]
  apply Set.preimage_mono
  apply Set.Subset.trans _ (Scheme.Hom.preimage_isoLocus_le_of_isPullback _
    (I.isPullback_blowupMulFst_of_disjoint J hd))
  rw [support_comap]
  exact Set.preimage_mono (f := I.blowupToBase) (hd.subset_compl_right.trans
    (J.blowupToBase.le_isoLocus_iff.mpr J.isIso_blowupToBase_restrict_compl_support))

/-- For disjoint supports, compatibility of each blowup with a given base change
implies compatibility of the blowup of the product with the same base change. -/
theorem isPullback_blowupMap_mul_of_disjoint
    (hd : Disjoint (I.support : Set X) (J.support : Set X)) (g : Y ⟶ X)
    (hi : IsPullback (I.comap g).blowupToBase (I.blowupMap g) g I.blowupToBase)
    (hj : IsPullback (J.comap g).blowupToBase (J.blowupMap g) g J.blowupToBase) :
    IsPullback ((I * J).comap g).blowupToBase ((I * J).blowupMap g) g (I * J).blowupToBase := by
  rw [isPullback_blowupMap_iff, comap_mul, comap_mul, isEffectiveCartier_mul_iff]
  refine ⟨I.isEffectiveCartier_comap_comap_mul_fst J hd g hi, ?_⟩
  rw [mul_comm I J]
  exact J.isEffectiveCartier_comap_comap_mul_fst I hd.symm g hj

variable {ι : Type*}

/-- For finitely many disjoint centers, the blowup comparison is cartesian
as soon as the individual comparisons are cartesian. -/
theorem isPullback_blowupMap_prod_of_pairwise_disjoint {t : Finset ι}
    (K : ι → X.IdealSheafData)
    (hd : Set.Pairwise (t : Set ι) fun a b ↦
      Disjoint ((K a).support : Set X) ((K b).support : Set X))
    (g : Y ⟶ X)
    (hp : ∀ i ∈ t, IsPullback ((K i).comap g).blowupToBase ((K i).blowupMap g)
      g (K i).blowupToBase) :
    IsPullback ((∏ i ∈ t, K i).comap g).blowupToBase
      ((∏ i ∈ t, K i).blowupMap g) g (∏ i ∈ t, K i).blowupToBase := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [isPullback_blowupMap_iff, Finset.prod_empty]
    simp [one_eq_top, isEffectiveCartier_top]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hh := disjoint_support_prod_of_forall (K a) K (t := t) fun j hj ↦
      hd (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) (by rintro rfl; contradiction)
    exact isPullback_blowupMap_mul_of_disjoint _ _ hh g
      (hp a (Finset.mem_insert_self _ _))
      (ih (hd.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
        (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)))

/-- A center disjoint from the blowup center lifts isomorphically, with the closed
subscheme structure given by the inverse-image ideal. -/
theorem isIso_subschemeMap_blowupToBase_of_disjoint
    (h : Disjoint (I.support : Set X) (J.support : Set X)) :
    IsIso (subschemeMap (I.comap J.blowupToBase) I J.blowupToBase
      (I.le_map_comap _)) := by
  let U : X.Opens := J.support.compl
  have hrange : Set.range I.subschemeι ⊆ Set.range U.ι := by
    rw [range_subschemeι, Scheme.Opens.range_ι]
    exact fun _ hx hxJ ↦ Set.disjoint_left.mp h hx hxJ
  let i := IsOpenImmersion.lift U.ι I.subschemeι hrange
  have hi : i ≫ U.ι = I.subschemeι := IsOpenImmersion.lift_fac _ _ _
  have hrest : IsIso (J.blowupToBase ∣_ U) := J.isIso_blowupToBase_restrict_compl_support
  have hp := IsPullback.of_hasPullback (J.blowupToBase ∣_ U) i
  have : IsIso (pullback.snd (J.blowupToBase ∣_ U) i) :=
    hp.isIso_snd_of_isIso
  have hsmall := hp.paste_horiz (isPullback_morphismRestrict J.blowupToBase U).flip
  rw [hi] at hsmall
  set m := subschemeMap (I.comap J.blowupToBase) I J.blowupToBase (I.le_map_comap _)
  have hbig : IsPullback (I.comap J.blowupToBase).subschemeι m J.blowupToBase I.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _ (subschemeMap_subschemeι _ _ _ _).symm (by simp)
  rw [← IsPullback.isoIsPullback_hom_snd _ _ hbig hsmall]
  infer_instance

end AlgebraicGeometry.Scheme.IdealSheafData
