/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.UnitRestriction
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Locality
import TauCeti.AlgebraicGeometry.Modules.Derived.Locality
import QPainleve.Algebra.Homology.DerivedCategory.BoundedTerms

/-! # Testing the derived pullback unit on perfect complexes -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty DerivedCategory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] (f : X ⟶ Y)

/-- The unit is invertible at every perfect complex if and only if it is invertible
at the structure sheaf. This can be checked on bounded finite free models locally. -/
theorem isPerfect_le_isoLocus_derivedPullbackAdj_unit_iff :
    isPerfect Y ≤ NatTrans.isoLocus f.derivedPullbackAdj.unit ↔
      IsIso (f.derivedPullbackAdj.unit.app ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules))) := by
  refine ⟨fun h ↦ (NatTrans.isoLocus_iff _ _).mp (h _
    (isPerfect_singleFunctor_obj (Y.isInvertible_le_isFiniteLocallyFree _
      (SheafOfModules.isInvertible_unit _)) 0)), ?_⟩
  intro h K hK
  choose U hx P hb hP he using isPerfect.exists_free_model_on_open hK
  let (x : Y) := HasDerivedCategory.standard (U x).toScheme.Modules
  have hc : iSup U = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  rw [NatTrans.isoLocus_iff, isIso_derivedCategory_iff_of_iSup_eq_top U hc]
  intro x
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U x).toScheme.Modules
  let D := NatTrans.isoLocus (f ∣_ U x).derivedPullbackAdj.unit
  rw [f.isIso_derivedRestrict_map_derivedPullbackAdj_unit_app_iff]
  obtain ⟨e⟩ := he x
  refine (NatTrans.isoLocus_iff _ _).mp (D.prop_of_iso e (D.prop_Q_obj_of_bounded (hb x) ?_))
  intro n
  obtain ⟨I, hI, ⟨a⟩⟩ := hP x n
  have e' := ((Scheme.Modules.restrictFunctor (U x).ι).mapDerivedCategorySingleFunctor 0).app
    (SheafOfModules.free I)
  refine D.prop_of_iso (e' ≪≫ (singleFunctor _ 0).mapIso
    (restrictFreeIso (U x).ι I ≪≫ a.symm)) ?_
  have hf : IsIso (f.derivedPullbackAdj.unit.app
      ((singleFunctor Y.Modules 0).obj (SheafOfModules.free I))) :=
    TauCeti.isIso_app_coconePt_of_forall_isIso_app
      (Functor.whiskerLeft (singleFunctor Y.Modules 0) f.derivedPullbackAdj.unit)
      (K := (Functor.const (Discrete I)).obj (𝟙_ Y.Modules))
      (SheafOfModules.isColimitFreeCofan I) fun _ ↦ h
  exact (NatTrans.isoLocus_iff _ _).mpr
    ((f.isIso_derivedRestrict_map_derivedPullbackAdj_unit_app_iff (U x) _).mp inferInstance)

/-- If the canonical map on the structure sheaf is invertible and higher direct images
vanish, the unit is invertible at every perfect complex on the base. -/
theorem isPerfect_le_isoLocus_derivedPullbackAdj_unit
    (hf : ∀ U, IsIso (f.app U))
    (h : ∀ q : ℕ, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules))) :
    isPerfect Y ≤ NatTrans.isoLocus f.derivedPullbackAdj.unit := by
  rw [f.isPerfect_le_isoLocus_derivedPullbackAdj_unit_iff]
  exact (NatTrans.isoLocus_iff _ _).mp
    (f.triangEnvelope_vectorBundle_le_isoLocus_derivedPullbackAdj_unit hf h _
      (le_triangEnvelope _ _ (ofObj_apply _
        (⟨_, Y.isInvertible_le_isFiniteLocallyFree _
          (SheafOfModules.isInvertible_unit _)⟩ : FiniteLocallyFreeSheaf Y))))

end AlgebraicGeometry.Scheme.Hom
