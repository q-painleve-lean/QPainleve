/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.ProjectiveLattice.Torsion
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.RingTheory.LaurentSeries.Basic
public import QPainleve.RingTheory.PowerSeries.BaseChange
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Changing coefficients of intervals between formal lattices

The lattice itself is extended over the power series ring. A quotient
between two nested lattices is supported at the origin and therefore
extends already over the coefficient ring. No flatness assumption on
the change of coefficients is needed.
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

local instance : IsLocalization (Algebra.algebraMapSubmonoid S⟦X⟧ T) S⸨X⸩ := by
  rw [Algebra.algebraMapSubmonoid_powers, PowerSeries.algebraMap_X]
  exact LaurentSeries.of_powerSeries_localization

local instance coefficientTower : IsScalarTower R⟦X⟧ S⸨X⸩ N := .to₁₃₄ R⟦X⟧ S⟦X⟧ S⸨X⸩ N

variable (L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M)

/-- Extend a formal lattice along a base change of its punctured module. -/
def extendCoefficients : ProjectiveLattice S⟦X⟧ S⸨X⸩ N := by
  have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  exact L.baseChange S⟦X⟧ T hf

@[simp] theorem toSubmodule_extendCoefficients :
    (L.extendCoefficients hf).toSubmodule = span S⟦X⟧ (f '' L) := by
  have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  rw [extendCoefficients, toSubmodule_baseChange]

@[simp] theorem mem_extendCoefficients_iff {x : N} :
    x ∈ L.extendCoefficients hf ↔ x ∈ span S⟦X⟧ (f '' L) := by
  rw [← mem_toSubmodule, toSubmodule_extendCoefficients]

theorem apply_mem_extendCoefficients {x : M} (hx : x ∈ L) :
    f x ∈ L.extendCoefficients hf := by
  have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  exact apply_mem_baseChange T hf hx

variable {L} {K : ProjectiveLattice R⟦X⟧ R⸨X⸩ M} (h : K ≤ L)

include h in
theorem extendCoefficients_mono : K.extendCoefficients hf ≤ L.extendCoefficients hf := by
  have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  exact baseChange_mono T hf h

local notation "U" => RelQuotient L K
local notation "V" => RelQuotient (extendCoefficients hf L) (extendCoefficients hf K)

/-- The map of relative quotients in the original power series coordinates. -/
def relQuotientCoefficientsMap (L K : ProjectiveLattice R⟦X⟧ R⸨X⸩ M) :
    RelQuotient L K →ₗ[R⟦X⟧] RelQuotient (L.extendCoefficients hf) (K.extendCoefficients hf) :=
  have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  Subquotient.map (p := L.toSubmodule) (q := K.toSubmodule)
    (p' := (L.extendCoefficients hf).toSubmodule.restrictScalars R⟦X⟧)
    (q' := (K.extendCoefficients hf).toSubmodule.restrictScalars R⟦X⟧)
    (f.restrictScalars R⟦X⟧) (fun _ hx ↦ L.apply_mem_extendCoefficients hf hx)
    (fun _ hx ↦ K.apply_mem_extendCoefficients hf hx)

@[simp] theorem relQuotientCoefficientsMap_mk (x : L.toSubmodule) :
    relQuotientCoefficientsMap hf L K (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨f x, L.apply_mem_extendCoefficients hf x.property⟩ :
        (L.extendCoefficients hf).toSubmodule) := by
  unfold relQuotientCoefficientsMap
  erw [Subquotient.map_mk]
  rfl

variable [Module R M] [IsScalarTower R R⟦X⟧ M] [Module S N] [IsScalarTower S S⟦X⟧ N]

local instance [Module R N] [IsScalarTower R S N] : IsScalarTower R S⟦X⟧ N :=
  .to₁₃₄ R S S⟦X⟧ N

local instance [Module R N] [IsScalarTower R S N] :
    IsScalarTower R R⟦X⟧ V := by
  have := IsScalarTower.to₁₃₄ R S S⟦X⟧ N
  have := IsScalarTower.to₁₂₄ R R⟦X⟧ S⟦X⟧ N
  infer_instance

include h in
/-- At the level of finite jets the induced map extends the coefficients
over the ground ring itself. -/
theorem isBaseChange_relQuotientCoefficientsMap [Module R N] [IsScalarTower R S N] :
    IsBaseChange S ((relQuotientCoefficientsMap hf L K).restrictScalars R) := by
  have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  rw [LinearMap.isBaseChange_restrictScalars_iff_of_isTorsion'_X _
    (isTorsion'_relQuotient T L K)]
  refine IsBaseChange.of_equiv (relQuotientBaseChangeEquiv (B' := S⟦X⟧) T hf h) ?_
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  erw [relQuotientBaseChangeEquiv_tmul_mk, relQuotientCoefficientsMap_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (one_smul _ _))

/-- Extension on an interval of lattices is tensoring the interval
over the coefficient ring. -/
def relQuotientCoefficientsEquiv (h : K ≤ L) : S ⊗[R] U ≃ₗ[S] V := by
  let := Module.compHom N (algebraMap R S)
  have := IsScalarTower.of_compHom R S N
  exact (isBaseChange_relQuotientCoefficientsMap hf h).equiv

@[simp] theorem relQuotientCoefficientsEquiv_tmul (s : S) (y : U) :
    relQuotientCoefficientsEquiv hf h (s ⊗ₜ[R] y) = s • relQuotientCoefficientsMap hf L K y := by
  let := Module.compHom N (algebraMap R S)
  have := IsScalarTower.of_compHom R S N
  rw [relQuotientCoefficientsEquiv, IsBaseChange.equiv_tmul, LinearMap.restrictScalars_apply]

@[simp] theorem relQuotientCoefficientsEquiv_symm_relQuotientCoefficientsMap (y : U) :
    (relQuotientCoefficientsEquiv hf h).symm (relQuotientCoefficientsMap hf L K y) =
      (1 : S) ⊗ₜ[R] y := by
  rw [LinearEquiv.symm_apply_eq, relQuotientCoefficientsEquiv_tmul, one_smul]

@[simp] theorem relQuotientCoefficientsEquiv_symm_mk (x : L.toSubmodule) :
    (relQuotientCoefficientsEquiv hf h).symm
      (Submodule.Quotient.mk (⟨f x, L.apply_mem_extendCoefficients hf x.property⟩ :
        (L.extendCoefficients hf).toSubmodule)) = (1 : S) ⊗ₜ[R] Submodule.Quotient.mk x := by
  rw [← relQuotientCoefficientsMap_mk hf (K := K) x,
    relQuotientCoefficientsEquiv_symm_relQuotientCoefficientsMap]

local notation "small(" K ")" => Submodule.restrictScalars R (toSubmodule K)
local notation "large(" K ")" => Submodule.restrictScalars S (toSubmodule (extendCoefficients hf K))

omit [Module R M] [IsScalarTower R R⟦X⟧ M] in
include h in
/-- Modulo the extended lower lattice, coefficient-linear combinations
of the original upper lattice suffice. This need not hold with the
lower lattice omitted. -/
theorem sup_span_image_eq_extendCoefficients :
    large(K) ⊔ span S (f '' L) = large(L) := by
  let := Module.compHom M (algebraMap R R⟦X⟧)
  have := IsScalarTower.of_compHom R R⟦X⟧ M
  let P := large(L)
  let Q := large(K)
  let W := span S (f '' L)
  have he : Q ≤ P := fun _ hx ↦ extendCoefficients_mono hf h hx
  have hw : W ≤ P := span_le.mpr <| Set.image_subset_iff.mpr fun _ hx ↦
    L.apply_mem_extendCoefficients hf hx
  let := Module.compHom N (algebraMap R S)
  have := IsScalarTower.of_compHom R S N
  have ha : (W.comap P.subtype).map (Q.comap P.subtype).mkQ = ⊤ := by
    refine top_unique ((isBaseChange_relQuotientCoefficientsMap hf h).span_range_eq_top.ge.trans
      (span_le.mpr ?_))
    rintro _ ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨⟨f y, L.apply_mem_extendCoefficients hf y.property⟩,
      subset_span ⟨y, y.property, rfl⟩, ?_⟩
    exact (relQuotientCoefficientsMap_mk hf (K := K) y).symm
  have hs := congrArg (Submodule.map P.subtype) ((Submodule.map_mkQ_eq_top _ _).mp ha)
  rwa [Submodule.map_sup, map_comap_subtype, map_comap_subtype, map_subtype_top,
    inf_eq_right.mpr he, inf_eq_right.mpr hw] at hs

include h in
/-- Finite projectivity and the rank of a graded piece are preserved under
arbitrary coefficient extension. -/
theorem finite_projective_rankAtStalk_extendCoefficients
    [Module.Finite R (small(L).Subquotient small(K))]
    [Module.Projective R (small(L).Subquotient small(K))] :
    Module.Finite S (large(L).Subquotient large(K)) ∧
      Module.Projective S (large(L).Subquotient large(K)) ∧
        ∀ x : PrimeSpectrum S, rankAtStalk (large(L).Subquotient large(K)) x =
          rankAtStalk (small(L).Subquotient small(K)) (PrimeSpectrum.comap (algebraMap R S) x) := by
  let e := relQuotientCoefficientsEquiv hf h
  have : Module.Finite R U := by assumption
  have : Module.Projective R U := by assumption
  refine ⟨Module.Finite.equiv e, Module.Projective.of_equiv e, fun x ↦ ?_⟩
  change rankAtStalk (R := S) V x =
    rankAtStalk (R := R) U (PrimeSpectrum.comap (algebraMap R S) x)
  rw [← rankAtStalk_eq_of_equiv e, rankAtStalk_baseChange]

end TauCeti.ProjectiveLattice
