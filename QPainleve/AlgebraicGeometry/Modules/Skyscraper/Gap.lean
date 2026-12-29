/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FieldPoint
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.PointAmplitude.Minimal
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Derived
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Stalk
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic

/-! # Gaps in derived fibers detected by shifted skyscrapers -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.DerivedDeRham TauCeti.AlgebraicGeometry.Coherent

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
  (x : X)

local notation "P" => (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (skyscraperResidueField x))

/-- The shift of a residue skyscraper tests the opposite degree of the derived fiber. -/
theorem subsingleton_hom_skyscraperResidueField_shift_iff_fieldHomologyRank_eq_zero
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))] (n : ℤ) :
    Subsingleton (K ⟶ (P)⟦n⟧) ↔
      ((linearStalkFunctor x).mapDerivedCategory.obj K).fieldHomologyRank
        (IsLocalRing.residue (X.presheaf.stalk x)) (-n) = 0 := by
  rw [subsingleton_hom_skyscraperResidueField_shift_iff x K n]
  exact subsingleton_hom_singleFunctor_shift_iff_fieldHomologyRank_eq_zero _ _ _

/-- All point tests vanish outside the support, with no boundedness hypothesis. -/
theorem subsingleton_hom_skyscraperResidueField_shift_of_notMem_cohomologySupport
    (hx : x ∉ cohomologySupport K) (n : ℤ) :
    Subsingleton (K ⟶ (P)⟦n⟧) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  rw [subsingleton_hom_skyscraperResidueField_shift_iff x K n]
  exact ⟨((notMem_cohomologySupport_iff K x).mp hx).eq_of_src⟩

/-- A fixed point test only needs to be checked on the support. -/
theorem subsingleton_hom_skyscraperResidueField_shift_iff_mem_cohomologySupport_imp
    (n : ℤ) :
    Subsingleton (K ⟶ (P)⟦n⟧) ↔
      (x ∈ cohomologySupport K → Subsingleton (K ⟶ (P)⟦n⟧)) := by
  refine ⟨fun h _ ↦ h, fun h ↦ ?_⟩
  by_cases hs : x ∈ cohomologySupport K
  · exact h hs
  · exact subsingleton_hom_skyscraperResidueField_shift_of_notMem_cohomologySupport x hs n

variable (hK : isPerfect X K)

include hK

/-- A missing morphism degree forces the corresponding cohomology stalk to vanish. -/
theorem subsingleton_stalk_homology_of_subsingleton_hom_skyscraperResidueField_shift
    (i : ℤ) (h : Subsingleton (K ⟶ (P)⟦-i⟧)) :
    Subsingleton (((homologyFunctor X.Modules i).obj K).presheaf.stalk x) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  have hr :=
    (subsingleton_hom_skyscraperResidueField_shift_iff_fieldHomologyRank_eq_zero x (-i)).mp h
  rw [neg_neg] at hr
  have hz := (isPerfect_linearStalkFunctor_obj x hK).isZero_homology_of_fieldHomologyRank_eq_zero
    i hr
  have e := ((linearStalkFunctor x).mapDerivedCategoryCompHomologyFunctorIso i).app K
  exact ModuleCat.isZero_iff_subsingleton.mp (e.isZero_iff.mp hz)

/-- The cohomology stalk immediately after a gap in the derived fiber is torsion-free. -/
theorem isTorsionFree_stalk_homology_of_subsingleton_hom_skyscraperResidueField_shift
    (i : ℤ) (h : Subsingleton (K ⟶ (P)⟦1 - i⟧)) :
    Module.IsTorsionFree (X.presheaf.stalk x)
      (((homologyFunctor X.Modules i).obj K).presheaf.stalk x) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  have hr :=
    (subsingleton_hom_skyscraperResidueField_shift_iff_fieldHomologyRank_eq_zero x (1 - i)).mp h
  rw [neg_sub] at hr
  have : Module.IsTorsionFree (X.presheaf.stalk x)
      (((linearStalkFunctor x).mapDerivedCategory ⋙
        homologyFunctor (ModuleCat (X.presheaf.stalk x)) i).obj K) :=
    (isPerfect_linearStalkFunctor_obj x hK).isTorsionFree_homology_of_fieldHomologyRank_prev_eq_zero
      i hr
  let e := (((linearStalkFunctor x).mapDerivedCategoryCompHomologyFunctorIso i).app K).toLinearEquiv
  exact e.symm.injective.moduleIsTorsionFree _ (LinearEquiv.map_smul e.symm)

/-- A point lies outside the support of a perfect complex exactly when every
map to a shifted residue skyscraper vanishes. -/
theorem notMem_cohomologySupport_iff_forall_subsingleton_hom_skyscraperResidueField_shift :
    x ∉ cohomologySupport K ↔ ∀ n : ℤ, Subsingleton (K ⟶ (P)⟦n⟧) := by
  refine ⟨fun hx ↦ subsingleton_hom_skyscraperResidueField_shift_of_notMem_cohomologySupport
    x hx, fun h ↦ ?_⟩
  rw [mem_cohomologySupport_iff, not_exists]
  intro i
  rw [mem_stalkSupport, not_nontrivial_iff_subsingleton]
  exact subsingleton_stalk_homology_of_subsingleton_hom_skyscraperResidueField_shift
    x hK i (h (-i))

end AlgebraicGeometry.Scheme.Modules
