/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine.Submodule
import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.Extension
import QPainleve.AlgebraicGeometry.Modules.Subobject.AffineRange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.Basic

/-! # Gluing submodules of sections on an affine cover -/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData

variable {X : Scheme.{u}} {M : X.Modules}

private theorem exists_extension (U : X.affineOpens) [QuasiCompact U.val.ι]
    [M.IsQuasicoherent] (S : Submodule Γ(X, U) Γ(M, U)) :
    ∃ D : M.AffineSubmoduleData, D.submodule U = S ∧
      ∀ (V : X.affineOpens) (_ : IsAffineOpen (U.val ⊓ V.val)) (x : Γ(M, V)),
        x ∈ D.submodule V ↔
          M.presheaf.map (homOfLE (inf_le_right (a := U.val) (b := V.val))).op x ∈
            Submodule.span Γ(X, U.val ⊓ V.val)
              (M.presheaf.map (homOfLE inf_le_left).op '' S) := by
  obtain ⟨N, _, f, _, hf, -⟩ := M.exists_mono_range_appₗ_eq_of_isAffineOpen S U.property
  let D := f.affineRange
  have hd : D.submodule U = S := (f.affineRange_submodule U).trans hf
  let g : M ⟶ (pushforward U.val.ι).obj (D.quotient.restrict U.val.ι) :=
    D.π ≫ (restrictAdjunction U.val.ι).unit.app D.quotient
  let E := (kernel.ι g).affineRange
  have he (V : X.affineOpens) {W : X.Opens} (hw : W = U.val ⊓ V.val)
      (hwv : W ≤ V.val) (x : Γ(M, V)) :
      x ∈ E.submodule V ↔ M.presheaf.map (homOfLE hwv).op x ∈ D.sections W := by
    let K := ShortComplex.mk (kernel.ι g) g (kernel.condition g)
    have h : Function.Exact ((kernel.ι g).app V) (g.app V) :=
      exact_app_of_mono (ShortComplex.exact_of_f_is_kernel K (kernelIsKernel g)) _
    rw [Hom.mem_affineRange_submodule_iff, ← Set.mem_range, ← h,
      ← D.π_app_eq_zero_iff, Hom.naturality_apply]
    unfold g
    rw [Hom.comp_app, ConcreteCategory.comp_apply, restrictAdjunction_unit_app_app]
    have eq : U.val.ι ''ᵁ U.val.ι ⁻¹ᵁ V.val = W := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, hw]
    clear hw
    subst W
    rfl
  refine ⟨E, ?_, fun V h x ↦ ?_⟩
  · ext x
    rw [he U (inf_idem _).symm le_rfl, ← hd, ← D.sections_eq U]
    change M.presheaf.map (𝟙 _) x ∈ _ ↔ _
    simp
  · rw [he V rfl inf_le_right, D.sections_eq ⟨_, h⟩, D.submodule_eq_span (U := U) inf_le_left, hd]

variable [M.IsQuasicoherent] {ι : Type*} (U : ι → X.affineOpens) (hc : ⨆ i, (U i).val = ⊤)

include hc in
/-- Containment of two systems of submodules can be checked on any affine cover. -/
theorem forall_submodule_le_iff_of_iSup_eq_top (D E : M.AffineSubmoduleData) :
    (∀ W, D.submodule W ≤ E.submodule W) ↔ ∀ i, D.submodule (U i) ≤ E.submodule (U i) := by
  have hi := Hom.imageSubobject_le_iff_forall_range_appₗ_le D.ι E.ι hc
    (fun i ↦ (U i).property)
  have he := Hom.imageSubobject_le_iff_forall_range_appₗ_le D.ι E.ι
    (iSup_affineOpens_eq_top X) (fun W ↦ W.property)
  simpa only [range_ι_appₗ, sections_eq] using he.symm.trans hi

include hc in
private theorem exists_intersection (D : ι → M.AffineSubmoduleData)
    (h : ∀ i j, (D i).submodule (U i) ≤ (D j).submodule (U i)) :
    ∃ E : M.AffineSubmoduleData, ∀ V, E.submodule V = ⨅ i, (D i).submodule V := by
  -- On each affine open a finite subcover suffices, simultaneously for
  -- every smaller affine. Restrictions only have to preserve finite meets.
  let F (V : X.affineOpens) := ⨅ i, (D i).submodule V
  have aux (I : Finset ι) : ∃ E : M.AffineSubmoduleData,
      (∀ V, F V ≤ E.submodule V) ∧ ∀ i ∈ I, ∀ V, E.submodule V ≤ (D i).submodule V := by
    classical
    induction I using Finset.induction_on with
    | empty =>
      refine ⟨Hom.affineRange (𝟙 M), fun V x _ ↦ ?_, by simp⟩
      exact (Hom.mem_affineRange_submodule_iff _ _ _).mpr ⟨x, by simp⟩
    | @insert i I _ ih =>
      obtain ⟨E, he, he'⟩ := ih
      refine ⟨D i ⊓ E, fun V ↦ le_inf (iInf_le _ i) (he V), fun j hj V ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact inf_le_left
      · exact inf_le_right.trans (he' j hj V)
  refine ⟨⟨F, ?_⟩, fun _ ↦ rfl⟩
  intro W V hVW
  obtain ⟨I, hI⟩ := W.property.isCompact.elim_finite_subcover
    (fun i ↦ ((U i).val : Set X)) (fun i ↦ (U i).val.isOpen) fun x _ ↦
      Set.mem_iUnion.mpr (TopologicalSpace.Opens.mem_iSup.mp
        (show x ∈ ⨆ i, (U i).val by rw [hc]; trivial))
  obtain ⟨E, he, he'⟩ := aux I
  have heq (B : X.affineOpens) (hb : B.val ≤ W.val) : F B = E.submodule B := by
    refine le_antisymm (he B) (le_iInf fun j x hx ↦ ?_)
    rw [← sections_eq]
    apply mem_sections_of_forall_exists
    intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hI (hb hp))
    obtain ⟨hi, hpi⟩ := Set.mem_iUnion.mp hi
    obtain ⟨A, hA, hpA, ha⟩ :=
      exists_isAffineOpen_mem_and_subset (show p ∈ B.val ⊓ (U i).val from ⟨hp, hpi⟩)
    have hl : A ≤ (U i).val := ha.trans inf_le_right
    have hu : (D i).submodule ⟨A, hA⟩ ≤ (D j).submodule ⟨A, hA⟩ := by
      rw [(D i).submodule_eq_span (U := U i) hl, (D j).submodule_eq_span (U := U i) hl]
      exact Submodule.span_mono (Set.image_mono (h i j))
    refine ⟨A, homOfLE (ha.trans inf_le_left), hpA, ?_⟩
    rw [sections_eq _ ⟨A, hA⟩]
    exact hu ((D i).map_mem_submodule (ha.trans inf_le_left) (he' i hi B hx))
  rw [heq W le_rfl, heq V hVW, E.submodule_eq_span hVW]

include hc in
/-- Submodules on an affine cover with affine pairwise intersections glue
uniquely if and only if restrictions from either chart land in the span of
restrictions from the other. The test only uses the given generators on each chart. -/
theorem existsUnique_submodule_eq_iff_of_iSup_eq_top
    (ha : ∀ i j, IsAffineOpen ((U i).val ⊓ (U j).val))
    (S : ∀ i, Submodule Γ(X, U i) Γ(M, U i)) :
    (∃! D : M.AffineSubmoduleData, ∀ i, D.submodule (U i) = S i) ↔
      ∀ i j, i ≠ j → Set.MapsTo
        (M.presheaf.map (homOfLE (inf_le_right (a := (U i).val) (b := (U j).val))).op)
        (S j) (Submodule.span Γ(X, (U i).val ⊓ (U j).val)
          (M.presheaf.map (homOfLE (inf_le_left (a := (U i).val) (b := (U j).val))).op ''
            (S i : Set Γ(M, U i)))) := by
  constructor
  · rintro ⟨D, hD, -⟩ i j _ x hx
    rw [← hD j] at hx
    rw [← hD i, ← D.submodule_eq_span (U := U i) (V := ⟨_, ha i j⟩) inf_le_left]
    exact D.map_mem_submodule inf_le_right hx
  intro h
  have hq (i : ι) : IsAffineHom (U i).val.ι := by
    refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ?_
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x ∈ ⨆ j, (U j).val by rw [hc]; trivial)
    refine ⟨_, hj, (U j).property, ?_⟩
    rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (U i).val.ι,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact ha i j
  choose D hd hmem using fun i ↦ exists_extension (U i) (S i)
  have hl (i j) : S i ≤ (D j).submodule (U i) := by
    by_cases hji : j = i
    · rw [hji, hd]
    exact fun x hx ↦ (hmem j (U i) (ha j i) x).mpr (h j i hji hx)
  obtain ⟨E, he⟩ := exists_intersection U hc D fun i j ↦ (hd i).le.trans (hl i j)
  have hD (i) : E.submodule (U i) = S i := by
    rw [he]
    exact le_antisymm ((iInf_le _ i).trans (hd i).le) (le_iInf (hl i))
  refine ⟨E, hD, fun D hE ↦ ?_⟩
  apply AffineSubmoduleData.ext
  funext W
  exact le_antisymm
    ((forall_submodule_le_iff_of_iSup_eq_top U hc D E).mpr (fun i ↦ by rw [hE, hD]) W)
    ((forall_submodule_le_iff_of_iSup_eq_top U hc E D).mpr (fun i ↦ by rw [hE, hD]) W)

end AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData
