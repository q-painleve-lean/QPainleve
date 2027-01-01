/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.RingTheory.LaurentSeries.Basic
import QPainleve.Algebra.Module.ProjectiveLattice.Torsion
import QPainleve.RingTheory.LaurentSeries.Localization
import QPainleve.RingTheory.PowerSeries.BaseChange
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.Dimension.BaseChange
import TauCeti.RingTheory.Spectrum.Prime.Rank.BaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Changing coefficients of intervals between formal lattices

The lattice itself is extended over the power series ring via
`ProjectiveLattice.baseChange`. A quotient between two nested lattices
is supported at the origin and therefore extends already over the
coefficient ring. No flatness assumption on the change of coefficients
is needed.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries TensorProduct
open Module Submodule

namespace TauCeti.ProjectiveLattice

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra R⸨X⸩ S⸨X⸩] [IsScalarTower R⟦X⟧ R⸨X⸩ S⸨X⸩]
    [AddCommGroup M] [Module R⟦X⟧ M] [Module R⸨X⸩ M]
    [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup N] [Module S⟦X⟧ N] [Module S⸨X⸩ N]
    [IsScalarTower S⟦X⟧ S⸨X⸩ N]
    [Module R⟦X⟧ N] [Module R⸨X⸩ N] [IsScalarTower R⟦X⟧ S⟦X⟧ N]
    [IsScalarTower R⸨X⸩ S⸨X⸩ N]
    {f : M →ₗ[R⸨X⸩] N} (hf : IsBaseChange S⸨X⸩ f)

local notation "T" => Submonoid.powers (PowerSeries.X : R⟦X⟧)

attribute [local instance] QPainleve.LaurentSeries.isLocalization_map_powers_X

local instance coefficientTower : IsScalarTower R⟦X⟧ S⸨X⸩ N := .to₁₃₄ R⟦X⟧ S⟦X⟧ S⸨X⸩ N

variable {L K : ProjectiveLattice R⟦X⟧ R⸨X⸩ M} (h : K ≤ L)
    [Module R M] [IsScalarTower R R⟦X⟧ M] [Module S N] [IsScalarTower S S⟦X⟧ N]

local instance [Module R N] [IsScalarTower R S N] : IsScalarTower R S⟦X⟧ N :=
  .to₁₃₄ R S S⟦X⟧ N

local instance [IsScalarTower R⟦X⟧ R⸨X⸩ N] [Module R N] [IsScalarTower R S N] :
    IsScalarTower R R⟦X⟧
      ((span S⟦X⟧ (f.restrictScalars R⟦X⟧ '' L.toSubmodule)).Subquotient
        (span S⟦X⟧ (f.restrictScalars R⟦X⟧ '' K.toSubmodule))) := by
  have := IsScalarTower.to₁₃₄ R S S⟦X⟧ N
  have := IsScalarTower.to₁₂₄ R R⟦X⟧ S⟦X⟧ N
  infer_instance

include hf h in
/-- At the level of finite jets the induced subquotient map extends the
coefficients over the ground ring itself. -/
theorem isBaseChange_toSpanSubquotient [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    [Module R N] [IsScalarTower R S N] :
    IsBaseChange S ((toSpanSubquotient S⟦X⟧ (f.restrictScalars R⟦X⟧)
      L.toSubmodule K.toSubmodule).restrictScalars R) := by
  rw [LinearMap.isBaseChange_restrictScalars_iff_of_isTorsion'_X _
    (isTorsion'_relQuotient T L K)]
  let eL : (L.baseChange S⟦X⟧ T hf).toSubmodule ≃ₗ[S⟦X⟧]
      span S⟦X⟧ (f.restrictScalars R⟦X⟧ '' L.toSubmodule) :=
    LinearEquiv.ofEq _ _ (toSubmodule_baseChange T hf L)
  let eQ : (L.baseChange S⟦X⟧ T hf).RelQuotient (K.baseChange S⟦X⟧ T hf) ≃ₗ[S⟦X⟧]
      (span S⟦X⟧ (f.restrictScalars R⟦X⟧ '' L.toSubmodule)).Subquotient
        (span S⟦X⟧ (f.restrictScalars R⟦X⟧ '' K.toSubmodule)) :=
    Submodule.Quotient.equiv _ _ eL (by
      ext ⟨x, hx⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
        LinearEquiv.coe_toLinearMap, toSubmodule_baseChange]
      exact ⟨fun ⟨w, hK, hEq⟩ ↦ by
          have hw : (w : N) = x := congrArg Subtype.val hEq
          exact hw ▸ hK,
        fun hxK ↦ ⟨⟨x, (toSubmodule_baseChange (B' := S⟦X⟧) T hf L).symm ▸ hx⟩, hxK, rfl⟩⟩)
  refine IsBaseChange.of_equiv ((relQuotientBaseChangeEquiv (B' := S⟦X⟧) T hf h).trans eQ) ?_
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [LinearEquiv.trans_apply, relQuotientBaseChangeEquiv_tmul_mk, toSpanSubquotient_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (one_smul _ _))

local notation "small(" K ")" => Submodule.restrictScalars R (toSubmodule K)
local notation "large(" K ")" => Submodule.restrictScalars S (span S⟦X⟧ (f '' (K : Set M)))

omit [Module R M] [IsScalarTower R R⟦X⟧ M] in
include hf h in
/-- Modulo the extended lower lattice, coefficient-linear combinations
of the original upper lattice suffice. This need not hold with the
lower lattice omitted. -/
theorem sup_span_image_eq_restrictScalars_span :
    large(K) ⊔ span S (f '' L) = large(L) := by
  let := Module.compHom M (algebraMap R R⟦X⟧)
  have := IsScalarTower.of_compHom R R⟦X⟧ M
  let P := large(L)
  let Q := large(K)
  let W := span S (f '' L)
  have he : Q ≤ P := span_mono (Set.image_mono h)
  have hw : W ≤ P := span_le.mpr <| Set.image_subset_iff.mpr fun x hx ↦
    subset_span ⟨x, hx, rfl⟩
  let := Module.compHom N (algebraMap R S)
  have := IsScalarTower.of_compHom R S N
  have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  have ha : (W.comap P.subtype).map (Q.comap P.subtype).mkQ = ⊤ := by
    refine top_unique ((isBaseChange_toSpanSubquotient hf h).span_range_eq_top.ge.trans
      (span_le.mpr ?_))
    rintro _ ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨⟨f y, subset_span ⟨y, y.property, rfl⟩⟩, subset_span ⟨y, y.property, rfl⟩, ?_⟩
    exact (toSpanSubquotient_mk S⟦X⟧ (f.restrictScalars R⟦X⟧) L.toSubmodule K.toSubmodule y).symm
  have hs := congrArg (fun U ↦ (U.comap (Q.comap P.subtype).mkQ).map P.subtype) ha
  rwa [Submodule.map_subtype_comap_mkQ_map_mkQ_comap_subtype Q W P,
    Submodule.comap_top, Submodule.map_subtype_top,
    inf_eq_right.mpr he, inf_eq_right.mpr hw] at hs

include hf h in
/-- Finite projectivity and the rank of a graded piece are preserved under
arbitrary coefficient extension. -/
theorem finite_projective_rankAtStalk_subquotient_span
    [Module.Finite R (small(L).Subquotient small(K))]
    [Module.Projective R (small(L).Subquotient small(K))] :
    Module.Finite S (large(L).Subquotient large(K)) ∧
      Module.Projective S (large(L).Subquotient large(K)) ∧
        ∀ x : PrimeSpectrum S, rankAtStalk (large(L).Subquotient large(K)) x =
          rankAtStalk (small(L).Subquotient small(K))
            (PrimeSpectrum.comap (algebraMap R S) x) := by
  let := Module.compHom N (algebraMap R S)
  have := IsScalarTower.of_compHom R S N
  have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  have hb := isBaseChange_toSpanSubquotient hf h
  have : Module.Finite R (RelQuotient L K) := by assumption
  have : Module.Projective R (RelQuotient L K) := by assumption
  exact ⟨hb.finite, Module.Projective.of_equiv hb.equiv,
    fun x ↦ Module.rankAtStalk_isBaseChange hb x⟩

end TauCeti.ProjectiveLattice
