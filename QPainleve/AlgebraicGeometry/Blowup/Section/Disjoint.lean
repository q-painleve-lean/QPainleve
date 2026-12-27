/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Disjoint
public import TauCeti.AlgebraicGeometry.Blowup.Product
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Blowup.Composition
public import TauCeti.AlgebraicGeometry.Blowup.Section.Basic
import TauCeti.AlgebraicGeometry.Blowup.Ample
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Simultaneous blowups of disjoint sections

The pullback of a blowup is given by the pulled-back ideal when the total transform
on the fiber product is effective Cartier. For a product of two ideals with disjoint
supports we compare with each factor. The projection from the simultaneous blowup
to the individual blowup is an isomorphism near that factor's exceptional divisor.
The Cartier criterion for the two factors therefore gives it for the product.

Applied to disjoint sections of a smooth family, the comparison works for arbitrary
base changes. The family of simultaneous blowups is smooth of the original relative
dimension. Projectivity over affine bases follows by finite presentation of the
section ideals, without a Noetherian assumption on the coefficient ring.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y S : Scheme.{u}} (I J : X.IdealSheafData)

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

private theorem exists_section_on_blowup {f : X ⟶ S} (s : S ⟶ X) [IsClosedImmersion s]
    (hs : s ≫ f = 𝟙 S)
    (hd : Disjoint (I.support : Set X) (Set.range s)) :
    ∃ (s' : S ⟶ I.blowup) (_ : IsClosedImmersion s'),
      s' ≫ I.blowupToBase ≫ f = 𝟙 S ∧ s'.ker = s.ker.comap I.blowupToBase := by
  have ha : Set.range s ⊆ I.blowupToBase.isoLocus :=
    hd.symm.subset_compl_right.trans
      (I.blowupToBase.le_isoLocus_iff.mpr I.isIso_blowupToBase_restrict_compl_support)
  let t := I.blowupToBase.liftOfRangeSubsetIsoLocus s ha
  have ht : t ≫ I.blowupToBase = s := I.blowupToBase.liftOfRangeSubsetIsoLocus_comp s ha
  have hp := I.blowupToBase.isPullback_of_isIso_of_range_subset_isoLocus
    (i := t) (e := 𝟙 S) (by simpa using ht) ha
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

variable {ι : Type*}

private theorem disjoint_support_prod_of_forall {t : Finset ι}
    (K : ι → X.IdealSheafData)
    (hd : ∀ i ∈ t, Disjoint (I.support : Set X) (K i).support) :
    Disjoint (I.support : Set X) (∏ i ∈ t, K i).support := by
  rw [support_finset_prod, TopologicalSpace.Closeds.coe_finset_sup]
  symm
  apply Set.subset_compl_iff_disjoint_right.mp
  exact Finset.sup_le_iff.mpr (fun a ha ↦ (hd a ha).symm.subset_compl_right)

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

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S : Scheme.{u}} {ι : Type*} {f : X ⟶ S} [IsSeparated f]
  (s : ι → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 S)
  (hd : Pairwise fun i j ↦ Disjoint (Set.range (s i)) (Set.range (s j)))

include hs hd

/-- The simultaneous blowup of a separated smooth family along finitely many
disjoint sections is smooth of the original relative dimension. -/
theorem smoothOfRelativeDimension_blowupToBase_prod_ker_comp
    {d : ℕ} [SmoothOfRelativeDimension d f] (t : Finset ι) :
    SmoothOfRelativeDimension d ((∏ i ∈ t, (s i).ker).blowupToBase ≫ f) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top]
    have := (Scheme.IdealSheafData.isEffectiveCartier_top X).isIso_blowupToBase
    simpa only [zero_add] using smoothOfRelativeDimension_comp 0 d
      (⊤ : X.IdealSheafData).blowupToBase f
  | @insert a t ha ih =>
    have hcl i : IsClosedImmersion (s i) := (s i).isClosedImmersion_of_comp_eq_id (hs i)
    rw [Finset.prod_insert ha, mul_comm]
    apply Scheme.IdealSheafData.smoothOfRelativeDimension_blowupToBase_mul_ker_comp
      _ f _ (hs a)
    have := hcl a
    symm
    rw [← (s a).isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker]
    apply Scheme.IdealSheafData.disjoint_support_prod_of_forall
    intro i hi
    have hci := hcl i
    rw [Scheme.Hom.support_ker (s i), (s i).isClosedEmbedding.isClosed_range.closure_eq,
      Scheme.Hom.support_ker, (s a).isClosedEmbedding.isClosed_range.closure_eq]
    exact hd (by rintro rfl; contradiction)

/-- The simultaneous blowup of disjoint sections in a smooth family commutes
with arbitrary changes of the parameter scheme. -/
theorem isIso_blowupBaseChangeHom_prod_ker [Smooth f] (t : Finset ι)
    {T : Scheme.{u}} (g : T ⟶ S) :
    let I := ∏ i ∈ t, (s i).ker
    IsIso (I.blowupBaseChangeHom (pullback.fst f g)) := by
  have hcl i := (s i).isClosedImmersion_of_comp_eq_id (hs i)
  let I := ∏ i ∈ t, (s i).ker
  let e := pullback.fst f g
  have hp : IsPullback (I.comap e).blowupToBase (I.blowupMap e) e I.blowupToBase := by
    refine Scheme.IdealSheafData.isPullback_blowupMap_prod_of_pairwise_disjoint
      (fun i ↦ (s i).ker) (t := t) ?_ e ?_
    · intro i _ j _ hij
      have := hcl i
      have := hcl j
      rw [Scheme.Hom.support_ker (s i), Scheme.Hom.support_ker (s j),
        (s i).isClosedEmbedding.isClosed_range.closure_eq,
        (s j).isClosedEmbedding.isClosed_range.closure_eq]
      exact hd hij
    · intro i _
      have := hcl i
      exact Scheme.Hom.isPullback_blowupMap_ker_of_comp_eq_id (f := f) (s i) (hs i) g
  have heq : hp.isoPullback.hom = I.blowupBaseChangeHom e := by
    apply pullback.hom_ext
    · rw [hp.isoPullback_hom_fst, I.blowupBaseChangeHom_fst]
    · rw [hp.isoPullback_hom_snd, I.blowupBaseChangeHom_snd]
  change IsIso (I.blowupBaseChangeHom e)
  rw [← heq]
  infer_instance

omit hd in
/-- For a separated family locally of finite type, the blowup along a product
of section ideals is proper over the family, even if the sections meet. -/
theorem isProper_blowupToBase_prod_ker [LocallyOfFiniteType f] (t : Finset ι) :
    IsProper (∏ i ∈ t, (s i).ker).blowupToBase := by
  apply Scheme.IdealSheafData.isProper_blowupToBase
  intro U
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top]
    simpa using Ideal.fg_top _
  | @insert a t ha ih =>
    have := (s a).isClosedImmersion_of_comp_eq_id (hs a)
    have : LocallyOfFinitePresentation (s a ≫ f) := by rw [hs]; infer_instance
    have := locallyOfFinitePresentation_of_comp (s a) f
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.ideal_mul]
    exact (IsClosedImmersion.fg_ideal_ker U).mul ih

omit [IsSeparated f] hs hd in
/-- Blowing up the product of the ideals of sections in a projective family
over an affine base gives a projective family over the same base. -/
theorem isProjectiveOver_blowup_prod_ker {R : Type u} [CommRing R] {Z : Scheme.{u}}
    [Z.Over (Spec (.of R))] [Z.IsProjectiveOver R] {ι : Type*} (x : ι → (Spec (.of R) ⟶ Z))
    (hx : ∀ i, x i ≫ (Z ↘ Spec (.of R)) = 𝟙 _) (t : Finset ι) :
    let I := ∏ i ∈ t, (x i).ker
    let : I.blowup.Over (Spec (.of R)) := ⟨I.blowupToBase ≫ (Z ↘ Spec (.of R))⟩
    I.blowup.IsProjectiveOver R := by
  intro I _
  let : I.blowupToBase.IsOver (Spec (.of R)) := ⟨rfl⟩
  have : IsProper I.blowupToBase := isProper_blowupToBase_prod_ker x hx t
  exact I.isProjectiveOver_blowup R

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.SplitEpi

open AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X S T : Scheme.{u}} {f : X ⟶ S} [IsSeparated f] [Smooth f]

/-- The simultaneous blowup of the pulled-back sections is the base change
of the simultaneous blowup over the original parameter scheme. -/
theorem isPullback_blowupToBase_comp_prod_ker_pullback_section
    {ι : Type*} (h : ι → SplitEpi f)
    (hd : _root_.Pairwise fun i j ↦
      Disjoint (Set.range (h i).section_) (Set.range (h j).section_))
    (t : Finset ι) (g : T ⟶ S) :
    let _ i := (h i).section_.isClosedImmersion_of_comp_eq_id (h i).id
    let I := ∏ i ∈ t, (h i).section_.ker
    let J := ∏ i ∈ t, ((h i).pullback g).section_.ker
    IsPullback (J.blowupToBase ≫ pullback.snd f g)
      (I.blowupMapOfEq (prod_ker_pullback_section t h g))
      g (I.blowupToBase ≫ f) := by
  intro _ I J
  have : IsIso (I.blowupBaseChangeHom (pullback.fst f g)) :=
    Scheme.Hom.isIso_blowupBaseChangeHom_prod_ker (fun i ↦ (h i).section_) (fun i ↦ (h i).id)
      hd t g
  exact (I.isPullback_blowupMapOfEq_of_isIso (prod_ker_pullback_section t h g)).paste_horiz
    (IsPullback.of_hasPullback f g).flip

end CategoryTheory.SplitEpi
