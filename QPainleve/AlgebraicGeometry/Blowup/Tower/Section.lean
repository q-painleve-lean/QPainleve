/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import Mathlib.Data.Fintype.Pi
public import QPainleve.AlgebraicGeometry.Blowup.Tower.IsoLocus.Basic
public import TauCeti.AlgebraicGeometry.Blowup.Section.Basic
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Ordered blowups of sections in a family

For a smooth family the blowup of a closed section commutes with arbitrary
base change. Here we transport an entire tower by pasting those pullback
squares. The ordered images of the centers on the starting scheme are recorded
as morphisms, so the comparison also works over nonreduced bases.

For disjoint sections the next section lifts through the isomorphism locus
of the preceding tower. This constructs the tower and proves uniqueness of
the lift of any isomorphism preserving the ordered sections.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {S X Y : Scheme.{u}} {n : ℕ}

/-- A tower over a family in which each center is the image of a closed section
on the preceding stage. The labels `s` record their projections to the original
family, which may coincide for infinitely near centers. -/
inductive IsSectionTower {S X : Scheme.{u}} (f : X ⟶ S) :
    {n : ℕ} → {Y : Scheme.{u}} → (Fin n → (S ⟶ X)) → BlowupTower X n Y → Prop
  /-- The empty tower has no sections. -/
  | nil (s : Fin 0 → (S ⟶ X)) : IsSectionTower f s .nil
  /-- Blow up one further section and record its image on the original scheme. -/
  | snoc {n : ℕ} {Y : Scheme.{u}} {s : Fin n → (S ⟶ X)} {T : BlowupTower X n Y}
      (hT : IsSectionTower f s T) (t : S ⟶ Y) [IsClosedImmersion t]
      (ht : t ≫ T.toBase ≫ f = 𝟙 S) :
      IsSectionTower f (Fin.snoc (α := fun _ ↦ S ⟶ X) s (t ≫ T.toBase)) (T.snoc t.ker)

namespace IsSectionTower

variable {f : X ⟶ S} {s : Fin n → (S ⟶ X)} {T : BlowupTower X n Y}

/-- Blowing up sections preserves smoothness and the relative dimension. -/
theorem smoothOfRelativeDimension {d : ℕ} [SmoothOfRelativeDimension d f]
    (hT : IsSectionTower f s T) : SmoothOfRelativeDimension d (T.toBase ≫ f) := by
  induction hT with
  | nil => simpa
  | snoc _ t ht ih =>
    rw [toBase_snoc, Category.assoc]
    exact t.smoothOfRelativeDimension_blowupToBase_comp_of_comp_eq_id (f := _ ≫ f) ht

/-- The projected centers have precisely the union of the labeled images as support. -/
theorem projectedCenterSupports (hT : IsSectionTower f s T) :
    T.projectedCenterSupports = ⋃ i, Set.range (s i) := by
  induction hT with
  | nil => simp
  | @snoc n Z s T hT t _ ht ih =>
    rw [projectedCenterSupports_snoc, ih, Scheme.Hom.support_ker,
      t.isClosedEmbedding.isClosed_range.closure_eq, ← Set.range_comp]
    rw [Set.iUnion_fin_add_one_eq_iUnion_castSucc]
    simp [Function.comp_def]

/-- A morphism missing the projected sections lands in the isomorphism locus. -/
theorem range_subset_isoLocus_of_disjoint {U : Scheme.{u}} (hT : IsSectionTower f s T)
    (a : U ⟶ X) (hd : ∀ i, Disjoint (Set.range a) (Set.range (s i))) :
    Set.range a ⊆ T.toBase.isoLocus := by
  rw [← T.toBase.compl_centre]
  apply Set.subset_compl_iff_disjoint_right.mpr
  apply Disjoint.mono_right T.centre_toBase_subset_projectedCenterSupports
  rw [hT.projectedCenterSupports]
  exact Set.disjoint_iUnion_right.mpr hd

/-- Disjoint sections of a separated family admit an ordered tower of blowups. -/
theorem exists_of_pairwise_disjoint [IsSeparated f]
    (s : Fin n → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 S)
    (hd : Pairwise fun i j ↦ Disjoint (Set.range (s i)) (Set.range (s j))) :
    ∃ (Y : Scheme.{u}) (T : BlowupTower X n Y), IsSectionTower f s T := by
  induction n with
  | zero => exact ⟨X, .nil, .nil _⟩
  | succ n ih =>
    obtain ⟨Y, T, hT⟩ := ih (Fin.init s) (fun i ↦ hs _)
      (hd.comp_of_injective (Fin.castSucc_injective _))
    have hdis := hT.range_subset_isoLocus_of_disjoint (s (Fin.last n)) fun i ↦
      hd (Fin.castSucc_ne_last i).symm
    let t := T.toBase.liftOfRangeSubsetIsoLocus _ hdis
    have ht : t ≫ T.toBase = s (Fin.last n) := T.toBase.liftOfRangeSubsetIsoLocus_comp _ hdis
    have hsec : t ≫ T.toBase ≫ f = 𝟙 S := by rw [← Category.assoc, ht, hs]
    have : IsClosedImmersion (s (Fin.last n) ≫ f) := by rw [hs]; infer_instance
    have := IsClosedImmersion.of_comp (s (Fin.last n)) f
    have hpb := T.toBase.isPullback_of_isIso_of_range_subset_isoLocus
      (i := t) (e := 𝟙 S) (by simpa using ht) hdis
    have : IsClosedImmersion t := MorphismProperty.of_isPullback hpb.flip inferInstance
    refine ⟨_, T.snoc t.ker, ?_⟩
    have h := hT.snoc t hsec
    rw [ht, Fin.snoc_init_self] at h
    exact h

/-- Every projected label is a section of the original family. -/
theorem comp_eq_id (hT : IsSectionTower f s T) (i : Fin n) : s i ≫ f = 𝟙 S := by
  induction hT with
  | nil => exact i.elim0
  | @snoc n _ s T hT t _ ht ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using ht
    · simpa using ih j

-- Tau Ceti treats the chosen categorical pullback. To iterate, transport
-- its blowup comparison along the isomorphism from a given pullback square.
private theorem exists_section_blowup_pullback {S' X' : Scheme.{u}}
    [Smooth f] {g : S' ⟶ S} {π : X' ⟶ X} {f' : X' ⟶ S'}
    (h : IsPullback π f' f g) (t : S ⟶ X) [IsClosedImmersion t] (ht : t ≫ f = 𝟙 S) :
    ∃ (t' : S' ⟶ X') (_ : IsClosedImmersion t') (σ : t'.ker.blowup ⟶ t.ker.blowup),
      t' ≫ f' = 𝟙 S' ∧ t' ≫ π = g ≫ t ∧
        IsPullback t'.ker.blowupToBase σ π t.ker.blowupToBase := by
  let t' := h.lift (g ≫ t) (𝟙 S') (by simp [ht])
  have ht' : t' ≫ f' = 𝟙 S' := h.lift_snd _ _ _
  have hcomm : t' ≫ π = g ≫ t := h.lift_fst _ _ _
  have hp : IsPullback t' g π t :=
    IsPullback.of_right (by rw [ht', ht]; exact .id_horiz g) hcomm h.flip
  have : IsClosedImmersion t' := MorphismProperty.of_isPullback hp.flip inferInstance
  have hk := h.ker_eq_comap_of_comp_eq_id ht ht' hcomm
  let e := h.isoPullback
  let a := SplitEpi.mk t ht
  have hker : t'.ker = (a.pullback g).section_.ker.comap e.hom := by
    rw [a.ker_pullback_section, ← comap_comp, h.isoPullback_hom_fst]
    exact hk
  let u := (a.pullback g).section_.ker.blowupMapOfEq hker
  let v := t.ker.blowupMapOfEq (a.ker_pullback_section g)
  refine ⟨t', ‹_›, u ≫ v, ht', hcomm, ?_⟩
  have ha := (a.pullback g).section_.ker.isPullback_blowupMapOfEq_of_flat hker
  have hb := a.isPullback_blowupMapOfEq_ker_pullback_section g
  simpa only [e, h.isoPullback_hom_fst] using ha.paste_vert hb

/-- Any base change of a section tower in a smooth family is a tower with
the pulled-back labels. Both the top and the marked sections are cartesian. -/
theorem exists_baseChange {S' X' : Scheme.{u}} {g : S' ⟶ S} {e : X' ⟶ X}
    {f' : X' ⟶ S'} (he : IsPullback e f' f g)
    {d : ℕ} [SmoothOfRelativeDimension d f] (hT : IsSectionTower f s T) :
    ∃ (Y' : Scheme.{u}) (U : BlowupTower X' n Y') (π : Y' ⟶ Y)
      (s' : Fin n → (S' ⟶ X')),
      IsSectionTower f' s' U ∧ IsPullback U.toBase π e T.toBase ∧
        ∀ i, IsPullback (s' i) g e (s i) := by
  induction hT with
  | nil =>
    refine ⟨X', .nil, e, Fin.elim0, .nil _, ?_, fun i ↦ i.elim0⟩
    simpa using IsPullback.id_horiz e
  | @snoc n Z s T hT t _ ht ih =>
    obtain ⟨Z', U, π, s', hU, hπ, hs⟩ := ih
    have := hT.smoothOfRelativeDimension (d := d)
    have := SmoothOfRelativeDimension.smooth d (T.toBase ≫ f)
    obtain ⟨t', hcl, σ, ht', hcomm, hpb⟩ :=
      exists_section_blowup_pullback (hπ.paste_horiz he.flip).flip t ht
    refine ⟨_, U.snoc t'.ker, σ, _, hU.snoc t' ht', ?_, ?_⟩
    · simpa only [toBase_snoc] using hpb.paste_horiz hπ
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
      apply IsPullback.of_right _ _ he.flip
      · rw [Category.assoc, Category.assoc, ht', ht]
        exact .id_horiz g
      · rw [Category.assoc, hπ.w, ← Category.assoc, hcomm, Category.assoc]
    · simpa using hs j

/-- An isomorphism matching the projected labels of two towers with disjoint
centers lifts uniquely in the given order. -/
theorem existsUnique_isLift_of_pairwise_disjoint {X' Y' : Scheme.{u}} {f' : X' ⟶ S}
    {s' : Fin n → (S ⟶ X')} {U : BlowupTower X' n Y'} (hT : IsSectionTower f s T)
    (hU : IsSectionTower f' s' U) (e : X ≅ X')
    (hd : Pairwise fun i j ↦ Disjoint (Set.range (s' i)) (Set.range (s' j)))
    (he : ∀ i, s i ≫ e.hom = s' i) :
    ∃! a : Y ≅ Y', IsLift e T U a := by
  suffices ∃ a : Y ≅ Y', IsLift e T U a by
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha, fun _ hb ↦ hb.unique ha⟩
  induction hT generalizing Y' with
  | nil =>
    cases hU
    exact ⟨e, IsLift.nil_iff.mpr rfl⟩
  | @snoc n Z s T hT t _ ht ih =>
    cases hU with
    | @snoc _ Z' s' U hU t' _ ht' =>
      obtain ⟨a, ha⟩ := ih hU
        (fun i j hij ↦ by simpa using hd ((Fin.castSucc_injective _).ne hij))
        (fun i ↦ by simpa using he i.castSucc)
      have hdis := hU.range_subset_isoLocus_of_disjoint (t' ≫ U.toBase) fun i ↦
        by simpa using hd (Fin.castSucc_ne_last i).symm
      have ha' : t ≫ a.hom = t' := by
        refine (U.toBase.eq_liftOfRangeSubsetIsoLocus hdis _ ?_).trans
          (U.toBase.eq_liftOfRangeSubsetIsoLocus hdis t' rfl).symm
        rw [Category.assoc, ha.hom_toBase]
        simpa using he (Fin.last n)
      have hker : t'.ker.comap a.hom = t.ker := by
        symm
        exact ker_eq_comap_of_isPullback _ (IsPullback.of_vert_isIso
          (show CommSq t (𝟙 S) a.hom t' from ⟨by simpa using ha'⟩))
      exact ⟨_, ha.snoc hker⟩

end IsSectionTower
end TauCeti.AlgebraicGeometry.BlowupTower
