/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
public import TauCeti.AlgebraicGeometry.Modules.Derived.ExtensionByZero.Basic
import QPainleve.CategoryTheory.Adjunction.MapBijective
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Restriction of maps out of a supported complex

If an open contains the support of the source, restriction to the open
computes all derived morphisms to any target. The key is the counit of
extension by zero, which can be tested after restriction.
-/

public noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe u w w' w''

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    {K L : DerivedCategory X.Modules}

section

variable (U : X.Opens) [HasDerivedCategory.{w'} U.toScheme.Modules]

theorem cohomologySupport_derivedExtendByZero_subset (A : DerivedCategory U.toScheme.Modules) :
    cohomologySupport ((derivedExtendByZero U).obj A) ⊆ U := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_cohomologySupport_iff.mp hx
  have he : ((homologyFunctor X.Modules i).obj ((derivedExtendByZero U).obj A)).stalkSupport =
      ((extendByZero U).obj ((homologyFunctor U.toScheme.Modules i).obj A)).stalkSupport :=
    stalkSupport_eq_of_iso (((extendByZero U).mapDerivedCategoryCompHomologyFunctorIso i).app A)
  rw [he] at hi
  by_contra hn
  exact not_nontrivial_iff_subsingleton.mpr
    (subsingleton_stalk_extendByZero U _ hn) (mem_stalkSupport.mp hi)

/-- Extension by zero takes the support to its image, without taking a closure. -/
@[simp] theorem cohomologySupport_derivedExtendByZero (A : DerivedCategory U.toScheme.Modules) :
    cohomologySupport ((derivedExtendByZero U).obj A) = U.ι '' cohomologySupport A := by
  have he : A ≅ U.ι.derivedRestrict.obj ((derivedExtendByZero U).obj A) :=
    asIso ((derivedExtendByZeroAdjunction U).unit.app A)
  conv_rhs => rw [cohomologySupport_eq_of_iso he, cohomologySupport_derivedRestrict,
    Set.image_preimage_eq_inter_range, U.range_ι]
  exact (Set.inter_eq_self_of_subset_left (cohomologySupport_derivedExtendByZero_subset U A)).symm

/-- The counit is invertible exactly on complexes with support in the open. -/
theorem isIso_derivedExtendByZeroAdjunction_counit_app_iff (K : DerivedCategory X.Modules) :
    IsIso ((derivedExtendByZeroAdjunction U).counit.app K) ↔ cohomologySupport K ⊆ U := by
  let adj := derivedExtendByZeroAdjunction U
  constructor
  · intro h
    rw [← cohomologySupport_eq_of_iso (L := K) (asIso (adj.counit.app K))]
    exact cohomologySupport_derivedExtendByZero_subset U _
  · intro hs
    refine (isIso_derivedRestrict_map_iff_of_cohomologySupport_subset U.ι _ ?_ ?_).mp ?_
    · rw [U.range_ι]
      exact cohomologySupport_derivedExtendByZero_subset U _
    · rwa [U.range_ι]
    · exact IsIso.of_isIso_fac_left (adj.right_triangle_components K)

end

/-- An open immersion containing the support of the source computes all morphisms
from the source. The target need not be supported on the same open. -/
theorem derivedRestrict_map_bijective_of_cohomologySupport_subset
    [HasDerivedCategory.{w'} Y.Modules] (j : Y ⟶ X) [IsOpenImmersion j]
    (hK : cohomologySupport K ⊆ Set.range j) (L : DerivedCategory X.Modules) :
    Function.Bijective (j.derivedRestrict.map : (K ⟶ L) → _) := by
  let := HasDerivedCategory.standard j.opensRange.toScheme.Modules
  let e := (derivedRestrictEquivalence j.isoOpensRange).symm
  let i : j.opensRange.ι.derivedRestrict ⋙ e.inverse ≅ j.derivedRestrict :=
    Scheme.Hom.derivedRestrictComp j.isoOpensRange.hom _ j j.isoOpensRange_hom_ι
  let adj := (e.toAdjunction.comp
    (derivedExtendByZeroAdjunction j.opensRange)).ofNatIsoRight i
  have := (isIso_derivedExtendByZeroAdjunction_counit_app_iff j.opensRange K).mpr hK
  have : IsIso (adj.counit.app K) := by
    simp only [adj, Adjunction.ofNatIsoRight, NatTrans.comp_app,
      Functor.whiskerRight_app, Adjunction.comp_counit_app]
    infer_instance
  exact adj.map_bijective_of_isIso_counit_app K L

/-- An isomorphism on a chart containing both supports lifts uniquely, including
its identification on the given chart. -/
theorem existsUnique_iso_of_cohomologySupport_subset
    [HasDerivedCategory.{w'} Y.Modules] (j : Y ⟶ X) [IsOpenImmersion j]
    (hK : cohomologySupport K ⊆ Set.range j) (hL : cohomologySupport L ⊆ Set.range j)
    (e : j.derivedRestrict.obj K ≅ j.derivedRestrict.obj L) :
    ∃! a : K ≅ L, j.derivedRestrict.mapIso a = e := by
  have hb := derivedRestrict_map_bijective_of_cohomologySupport_subset j hK L
  obtain ⟨a, ha⟩ := hb.surjective e.hom
  have := (isIso_derivedRestrict_map_iff_of_cohomologySupport_subset j a hK hL).mp
    (by rw [ha]; infer_instance)
  refine ⟨asIso a, Iso.ext ha, fun b hb' ↦ Iso.ext (hb.injective ?_)⟩
  exact (congrArg Iso.hom hb').trans ha.symm

/-- A target vanishing on a neighborhood of the source support admits
only the zero morphism from the source. -/
theorem subsingleton_hom_of_disjoint_cohomologySupport_closure
    (h : Disjoint (cohomologySupport K) (closure (cohomologySupport L))) :
    Subsingleton (K ⟶ L) := by
  let U : X.Opens := ⟨(closure (cohomologySupport L))ᶜ, isClosed_closure.isOpen_compl⟩
  let := HasDerivedCategory.standard U.toScheme.Modules
  have hs : cohomologySupport K ⊆ Set.range U.ι := by
    rw [U.range_ι]
    exact Set.disjoint_left.mp h
  have hz : IsZero (U.ι.derivedRestrict.obj L) := by
    rw [isZero_derivedRestrict_iff_disjoint_cohomologySupport, U.range_ι]
    exact disjoint_compl_left.mono_right subset_closure
  have := (hz.unique_from (U.ι.derivedRestrict.obj K)).some
  exact (derivedRestrict_map_bijective_of_cohomologySupport_subset U.ι hs L).1.subsingleton

end AlgebraicGeometry.Scheme.Modules
