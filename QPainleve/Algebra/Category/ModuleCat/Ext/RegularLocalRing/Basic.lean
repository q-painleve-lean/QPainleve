/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Ext.RegularSequence.Evaluation
public import QPainleve.Algebra.Category.ModuleCat.Ext.RegularSequence.Vanishing
public import QPainleve.RingTheory.RegularLocalRing.Parameters
import QPainleve.RingTheory.Ideal.Colon

/-!
# Evaluation at the closed point of a regular local ring

Every nonzero top Ext class for the residue field computes reduction of sections
modulo the maximal ideal.
-/

public section

open CategoryTheory.Abelian CategoryTheory.Abelian.Ext IsLocalRing ModuleCat
  Pointwise RingTheory.Sequence

universe u

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {d : ℕ}

/-- The top Ext from the residue field into the regular local ring is simple. -/
theorem isSimpleModule_ext_residueField (hd : ringKrullDim R = d) :
    IsSimpleModule R (Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R R) d) := by
  obtain ⟨rs, hs, rfl, hr⟩ := exists_isRegular_ofList_eq_maximalIdeal hd
  have hr := hr.toIsWeaklyRegular
  rw [← hs, hr.isSimpleModule_topExt_iff, hs]
  infer_instance

/-- Top Ext from the residue field into any proper quotient of a regular local
ring is a copy of the residue field. -/
theorem nonempty_linearEquiv_ext_residueField_quotient (hd : ringKrullDim R = d)
    {J : Ideal R} (hJ : J ≤ maximalIdeal R) :
    Nonempty (Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R (R ⧸ J)) d ≃ₗ[R]
      R ⧸ maximalIdeal R) := by
  obtain ⟨rs, hs, rfl, hr⟩ := exists_isRegular_ofList_eq_maximalIdeal hd
  have hr := hr.toIsWeaklyRegular
  rw [← hs] at hJ ⊢
  obtain ⟨η, hη⟩ := hr.exists_span_singleton_eq_top_ext_quotient
  exact ⟨hr.topExtQuotientEquiv hη J ≪≫ₗ Submodule.quotEquivOfEq _ _ (sup_eq_right.mpr hJ)⟩

/-- The residue field has no Ext into the local ring away from the top degree. -/
theorem subsingleton_ext_residueField_of_ne (hd : ringKrullDim R = d)
    {i : ℕ} (hi : i ≠ d) :
    Subsingleton (Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R R) i) := by
  obtain ⟨rs, hs, rfl, hr⟩ := exists_isRegular_ofList_eq_maximalIdeal hd
  have hr := hr.toIsWeaklyRegular
  rw [← hs]
  rcases hi.lt_or_gt with h | h
  · exact hr.subsingleton_ext_of_lt_length_of_isWeaklyRegular (X := of R R)
      (Ideal.mem_radical_annihilator_quotient rs) h
  · exact hr.subsingleton_ext_quotient_of_length_lt _ h

private theorem fiber_and_sectionMap (hd : ringKrullDim R = d)
    {η : Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R R) d} (hη : η ≠ 0)
    (N : ModuleCat.{u} R) :
    (∃ e : (N ⧸ (maximalIdeal R • ⊤ : Submodule R N)) ≃ₗ[R]
      Ext.{u} (of R (R ⧸ maximalIdeal R)) N d,
      ∀ x : N, e (Submodule.Quotient.mk x) = extSectionMap η N x) ∧
    Function.Surjective (extSectionMap η N) ∧
      LinearMap.ker (extSectionMap η N) = maximalIdeal R • ⊤ := by
  have := isSimpleModule_ext_residueField hd
  have hgen := IsSimpleModule.span_singleton_eq_top R hη
  obtain ⟨rs, hs, rfl, hr⟩ := exists_isRegular_ofList_eq_maximalIdeal hd
  have hr := hr.toIsWeaklyRegular
  clear hη
  revert η
  rw [← hs]
  exact fun {_} h ↦ ⟨⟨(hr.topExtEquiv h N).symm, hr.topExtEquiv_symm_mk h N⟩,
    hr.surjective_extSectionMap_and_ker_eq h N⟩

/-- A nonzero top class identifies the closed fiber of any module with its top Ext
from the residue field, by pushing the class along each element. -/
noncomputable def fiberEquivExt (hd : ringKrullDim R = d)
    {η : Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R R) d} (hη : η ≠ 0)
    (N : ModuleCat.{u} R) :
    (N ⧸ (maximalIdeal R • ⊤ : Submodule R N)) ≃ₗ[R]
      Ext.{u} (of R (R ⧸ maximalIdeal R)) N d :=
  (fiber_and_sectionMap hd hη N).1.choose

@[simp↓] theorem fiberEquivExt_mk (hd : ringKrullDim R = d)
    {η : Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R R) d} (hη : η ≠ 0)
    (N : ModuleCat.{u} R) (x : N) :
    fiberEquivExt hd hη N (Submodule.Quotient.mk x) = extSectionMap η N x :=
  (fiber_and_sectionMap hd hη N).1.choose_spec x

/-- The inverse comparison recovers the fiber coordinate of a pushed class. -/
@[simp↓] theorem fiberEquivExt_symm_extSectionMap (hd : ringKrullDim R = d)
    {η : Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R R) d} (hη : η ≠ 0)
    (N : ModuleCat.{u} R) (x : N) :
    (fiberEquivExt hd hη N).symm (extSectionMap η N x) = Submodule.Quotient.mk x :=
  (LinearEquiv.symm_apply_eq _).mpr (fiberEquivExt_mk hd hη N x).symm

/-- Pushing any nonzero top class along sections of a module gives a quotient
map whose kernel consists of sections vanishing at the closed point. -/
theorem surjective_extSectionMap_and_ker_eq (hd : ringKrullDim R = d)
    {η : Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R R) d} (hη : η ≠ 0)
    (N : ModuleCat.{u} R) :
    Function.Surjective (extSectionMap η N) ∧
      LinearMap.ker (extSectionMap η N) = maximalIdeal R • ⊤ :=
  (fiber_and_sectionMap hd hη N).2

/-- Pushing a nonzero top class along a family of elements spans Ext exactly
when their images span the closed fiber. The module need not be finite. -/
theorem span_range_extSectionMap_comp_eq_top_iff (hd : ringKrullDim R = d)
    {η : Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R R) d} (hη : η ≠ 0)
    (N : ModuleCat.{u} R) {ι : Type*} (g : ι → N) :
    Submodule.span R (Set.range (η.extSectionMap N ∘ g)) = ⊤ ↔
      (Submodule.span R (Set.range g)).map (Submodule.mkQ (maximalIdeal R • ⊤)) = ⊤ := by
  obtain ⟨hs, hker⟩ := surjective_extSectionMap_and_ker_eq hd hη N
  rw [Set.range_comp, Submodule.span_image, LinearMap.map_eq_top_iff
    (LinearMap.range_eq_top.mpr hs), hker, sup_comm, Submodule.map_mkQ_eq_top]

end IsRegularLocalRing
