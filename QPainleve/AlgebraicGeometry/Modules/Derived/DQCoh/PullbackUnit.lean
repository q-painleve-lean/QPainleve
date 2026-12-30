/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.Pullback
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Unit
import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.Localizing
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Coproduct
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
    (h : isPerfect Y ≤ NatTrans.isoLocus f.derivedPullbackAdj.unit) :
    DQCoh Y ≤ NatTrans.isoLocus f.derivedPullbackAdj.unit := by
  let P := DQCoh Y ⊓ NatTrans.isoLocus f.derivedPullbackAdj.unit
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
    exact TauCeti.isIso_app_coconePt_of_forall_isIso_app f.derivedPullbackAdj.unit
      p.isColimit fun j ↦ (NatTrans.isoLocus_iff _ _).mp (p.prop_diag_obj j).2
  exact (DQCoh_le_of_isPerfect_le (P := P)
    (le_inf (fun _ ↦ DQCoh.of_isPerfect) h)).trans inf_le_right

/-- For a quasi-compact quasi-separated morphism, invertibility of the derived unit
on the structure sheaf detects invertibility on all quasi-coherent complexes. -/
theorem DQCoh_le_isoLocus_derivedPullbackAdj_unit_iff :
    DQCoh Y ≤ NatTrans.isoLocus f.derivedPullbackAdj.unit ↔
      IsIso (f.derivedPullbackAdj.unit.app ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules))) := by
  refine ⟨fun h ↦ f.isPerfect_le_isoLocus_derivedPullbackAdj_unit_iff.mp
    (fun _ hK ↦ h _ (DQCoh.of_isPerfect hK)), ?_⟩
  intro h K hK
  let V (i : Y.affineOpens) := i.val
  rw [NatTrans.isoLocus_iff, isIso_derivedCategory_iff_of_iSup_eq_top V (iSup_affineOpens_eq_top Y)]
  intro i
  have : IsAffine (V i) := i.property
  rw [f.isIso_derivedRestrict_map_derivedPullbackAdj_unit_app_iff]
  refine (NatTrans.isoLocus_iff _ _).mp ((f ∣_ V i).le_isoLocus_unit ?_ _
    (DQCoh.restrict _ hK))
  rw [(f ∣_ V i).isPerfect_le_isoLocus_derivedPullbackAdj_unit_iff]
  let e := ((Scheme.Modules.restrictFunctor (V i).ι).mapDerivedCategorySingleFunctor 0).app
      (𝟙_ Y.Modules) ≪≫ (singleFunctor _ 0).mapIso (restrictUnitIso (V i).ι)
  exact ((f ∣_ V i).derivedPullbackAdj.unit.isIso_app_iff_of_iso e).mp
    ((f.isIso_derivedRestrict_map_derivedPullbackAdj_unit_app_iff (V i) _).mp inferInstance)

/-- The ordinary structure sheaf conditions give recovery by derived direct image
after pullback on every unbounded complex with quasi-coherent cohomology. -/
theorem DQCoh_le_isoLocus_derivedPullbackAdj_unit
    (hf : ∀ U, IsIso (f.app U))
    (h : ∀ q : ℕ, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules))) :
    DQCoh Y ≤ NatTrans.isoLocus f.derivedPullbackAdj.unit :=
  f.DQCoh_le_isoLocus_derivedPullbackAdj_unit_iff.mpr
    (f.isPerfect_le_isoLocus_derivedPullbackAdj_unit_iff.mp
      (f.isPerfect_le_isoLocus_derivedPullbackAdj_unit hf h))

end AlgebraicGeometry.Scheme.Hom
