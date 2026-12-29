/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Ext.RegularSequence.Cartier
public import Mathlib.RingTheory.RegularLocalRing.Defs

import TauCeti.RingTheory.RegularLocalRing.Quotient
import TauCeti.RingTheory.Regular.Generators

/-!
# Evaluation at the closed point of a regular local ring

Every nonzero top Ext class for the residue field computes reduction of sections
modulo the maximal ideal. With coefficients in a Cartier divisor through the point,
the two surviving Ext groups are copies of the residue field.
-/

public section

open CategoryTheory.Abelian CategoryTheory.Abelian.Ext IsLocalRing ModuleCat
  Pointwise RingTheory.Sequence

universe u

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {d : ℕ}

private theorem exists_parameters (hd : ringKrullDim R = d) :
    ∃ rs : List R, Ideal.ofList rs = maximalIdeal R ∧ rs.length = d ∧ IsWeaklyRegular R rs := by
  let := Ideal.Quotient.field (maximalIdeal R)
  obtain ⟨rs, hs, hr⟩ :=
    (maximalIdeal R).exists_isRegular_ofList_eq_of_isRegularLocalRing_quotient
  refine ⟨rs, hs, ?_, hr.toIsWeaklyRegular⟩
  rw [hr.length_eq_spanFinrank, hs]
  exact_mod_cast (spanFinrank_maximalIdeal (R := R)).trans hd

/-- The top Ext from the residue field into the regular local ring is simple. -/
theorem isSimpleModule_ext_residueField (hd : ringKrullDim R = d) :
    IsSimpleModule R (Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R R) d) := by
  obtain ⟨rs, hs, rfl, hr⟩ := exists_parameters hd
  rw [← hs, hr.isSimpleModule_topExt_iff, hs]
  infer_instance

/-- The residue field has no Ext into the local ring away from the top degree. -/
theorem subsingleton_ext_residueField_of_ne (hd : ringKrullDim R = d)
    {i : ℕ} (hi : i ≠ d) :
    Subsingleton (Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R R) i) := by
  obtain ⟨rs, hs, rfl, hr⟩ := exists_parameters hd
  rcases hi.lt_or_gt with h | h
  · refine hr.subsingleton_ext_of_lt_length_of_isWeaklyRegular (X := of R R) ?_ h
    change ∀ x ∈ rs, x ∈ (Module.annihilator R (R ⧸ maximalIdeal R)).radical
    rw [Ideal.annihilator_quotient]
    intro x hx
    exact Ideal.le_radical (hs ▸ (show x ∈ Ideal.ofList rs from Ideal.subset_span hx))
  · rw [← hs]
    exact hr.subsingleton_ext_quotient_of_length_lt _ h

/-- Pushing any nonzero top class along sections of a module gives a quotient
map whose kernel consists of sections vanishing at the closed point. -/
theorem surjective_extSectionMap_and_ker_eq (hd : ringKrullDim R = d)
    {η : Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R R) d} (hη : η ≠ 0)
    (N : ModuleCat.{u} R) :
    Function.Surjective (extSectionMap η N) ∧
      LinearMap.ker (extSectionMap η N) = maximalIdeal R • ⊤ := by
  have := isSimpleModule_ext_residueField hd
  have hgen := IsSimpleModule.span_singleton_eq_top R hη
  obtain ⟨rs, hs, rfl, hr⟩ := exists_parameters hd
  clear hη
  revert η
  rw [← hs]
  exact fun {_} h ↦ hr.surjective_extSectionMap_and_ker_eq h N

/-- For a Cartier divisor through the closed point, Ext into its local ring
is a copy of the residue field in the top two degrees and vanishes elsewhere. -/
theorem ext_residueField_quotSpanSingleton {n : ℕ} (hd : ringKrullDim R = ↑(n + 1 : ℕ))
    {x : R} (hx : IsSMulRegular R x) (hm : x ∈ maximalIdeal R) :
    Nonempty (Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R (R ⧸ Ideal.span {x})) n ≃ₗ[R]
      R ⧸ maximalIdeal R) ∧
    Nonempty (Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R (R ⧸ Ideal.span {x})) (n + 1) ≃ₗ[R]
      R ⧸ maximalIdeal R) ∧
    ∀ i : ℕ, i ≠ n → i ≠ n + 1 →
      Subsingleton (Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R (R ⧸ Ideal.span {x})) i) := by
  obtain ⟨rs, hs, hl, hr⟩ := exists_parameters hd
  rw [← hs] at hm ⊢
  obtain ⟨η, hη⟩ := hr.exists_span_singleton_eq_top_ext_quotient
  refine ⟨⟨hr.extQuotSpanSingletonEquivOfMem hη hx hl.symm hm⟩, ?_, ?_⟩
  · rw [← hl]
    exact ⟨hr.topExtQuotientEquiv hη (Ideal.span {x}) ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (sup_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hm))⟩
  · intro i hi hi'
    rw [← not_nontrivial_iff_subsingleton, hr.nontrivial_ext_quotSpanSingleton_iff hx, hl]
    simp [hi, hi']

end IsRegularLocalRing
