/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.Pullback.Adjunction
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Unit
import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.Generator.Localizing
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
import TauCeti.AlgebraicGeometry.Modules.Derived.Locality
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans

/-! # The derived pullback unit on quasi-coherent complexes -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]

private theorem le_isoLocus_unit [CompactSpace Y] [QuasiSeparatedSpace Y]
    (h : isPerfect Y ≤ NatTrans.isoLocus f.derivedPullbackTotalDirectImageAdjunction.unit) :
    DQCoh Y ≤ NatTrans.isoLocus f.derivedPullbackTotalDirectImageAdjunction.unit := by
  let P := DQCoh Y ⊓ NatTrans.isoLocus f.derivedPullbackTotalDirectImageAdjunction.unit
  have hc : ∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J) := by
    intro J
    constructor
    rintro K ⟨p⟩
    have hK := (DQCoh Y).prop_of_isColimit p.isColimit fun j ↦ (p.prop_diag_obj j).1
    refine ⟨hK, (NatTrans.isoLocus_iff _ _).mpr ?_⟩
    have := f.preservesColimit_totalDirectImage
      (fun j : J ↦ f.derivedPullback.obj (p.diag.obj ⟨j⟩))
      fun j ↦ f.derivedPullback_mem_DQCoh (p.prop_diag_obj ⟨j⟩).1
    have : PreservesColimit (p.diag ⋙ f.derivedPullback) f.totalDirectImage :=
      preservesColimit_of_iso_diagram _ (Discrete.natIso fun _ ↦ Iso.refl _ :
        Discrete.functor (fun j : J ↦ f.derivedPullback.obj (p.diag.obj ⟨j⟩)) ≅
          p.diag ⋙ f.derivedPullback)
    exact TauCeti.isIso_app_coconePt_of_forall_isIso_app
        f.derivedPullbackTotalDirectImageAdjunction.unit
      p.isColimit fun j ↦ (NatTrans.isoLocus_iff _ _).mp (p.prop_diag_obj j).2
  exact (DQCoh_le_of_isPerfect_le (P := P)
    (le_inf (fun _ ↦ DQCoh.of_isPerfect) h)).trans inf_le_right

/-- For a quasi-compact quasi-separated morphism, invertibility of the derived unit
on the structure sheaf detects invertibility on all quasi-coherent complexes. -/
theorem DQCoh_le_isoLocus_derivedPullbackTotalDirectImageAdjunction_unit_iff :
    DQCoh Y ≤ NatTrans.isoLocus f.derivedPullbackTotalDirectImageAdjunction.unit ↔
      IsIso (f.derivedPullbackTotalDirectImageAdjunction.unit.app
        ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules))) := by
  refine ⟨fun h ↦ f.isPerfect_le_isoLocus_derivedPullbackTotalDirectImageAdjunction_unit_iff.mp
    (fun _ hK ↦ h _ (DQCoh.of_isPerfect hK)), ?_⟩
  intro h K hK
  let V (i : Y.affineOpens) := i.val
  rw [NatTrans.isoLocus_iff, isIso_derivedCategory_iff_of_iSup_eq_top V (iSup_affineOpens_eq_top Y)]
  intro i
  have : IsAffine (V i) := i.property
  rw [f.isIso_derivedRestrict_map_derivedPullbackTotalDirectImageAdjunction_unit_app_iff]
  refine (NatTrans.isoLocus_iff _ _).mp ((f ∣_ V i).le_isoLocus_unit ?_ _
    (DQCoh.restrict _ hK))
  rw [(f ∣_ V i).isPerfect_le_isoLocus_derivedPullbackTotalDirectImageAdjunction_unit_iff]
  let e := ((Scheme.Modules.restrictFunctor (V i).ι).mapDerivedCategorySingleFunctor 0).app
      (𝟙_ Y.Modules) ≪≫ (singleFunctor _ 0).mapIso (restrictUnitIso (V i).ι)
  exact ((f ∣_ V i).derivedPullbackTotalDirectImageAdjunction.unit.isIso_app_iff_of_iso e).mp
    ((f.isIso_derivedRestrict_map_derivedPullbackTotalDirectImageAdjunction_unit_app_iff
        (V i) _).mp inferInstance)

/-- The unit on the quasi-coherent derived category is invertible if and only if the
ambient unit is invertible at the structure sheaf. -/
theorem isIso_derivedPullbackDQCohAdj_unit_iff :
    IsIso f.derivedPullbackDQCohAdj.unit ↔
      IsIso (f.derivedPullbackTotalDirectImageAdjunction.unit.app
        ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules))) := by
  rw [← f.DQCoh_le_isoLocus_derivedPullbackTotalDirectImageAdjunction_unit_iff,
      NatTrans.isIso_iff_isIso_app]
  simp only [← ObjectProperty.isIso_hom_iff, derivedPullbackDQCohAdj_unit_app_hom]
  exact ⟨fun h K hK ↦ (NatTrans.isoLocus_iff _ _).mpr (h ⟨K, hK⟩),
    fun h K ↦ (NatTrans.isoLocus_iff _ _).mp (h _ K.property)⟩

/-- Full faithfulness of pullback on the quasi-coherent derived category can be tested
on the structure sheaf alone. -/
theorem fullyFaithful_derivedPullbackDQCoh_iff :
    Nonempty f.derivedPullbackDQCoh.FullyFaithful ↔
      IsIso (f.derivedPullbackTotalDirectImageAdjunction.unit.app
        ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules))) := by
  rw [← f.isIso_derivedPullbackDQCohAdj_unit_iff]
  constructor
  · rintro ⟨h⟩
    have := h.full
    have := h.faithful
    infer_instance
  · intro h
    exact ⟨f.derivedPullbackDQCohAdj.fullyFaithfulLOfIsIsoUnit⟩

end AlgebraicGeometry.Scheme.Hom
