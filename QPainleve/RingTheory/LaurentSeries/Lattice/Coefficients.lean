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

local instance : IsScalarTower R⟦X⟧ S⸨X⸩ N := .to₁₃₄ R⟦X⟧ S⟦X⟧ S⸨X⸩ N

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
def relQuotientCoefficientsMap (h : K ≤ L) :
    U →ₗ[R⟦X⟧] V :=
  have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  let e : S⟦X⟧ ⊗[R⟦X⟧] U ≃ₗ[S⟦X⟧] V := relQuotientBaseChangeEquiv T hf h
  e.toLinearMap.restrictScalars R⟦X⟧ ∘ₗ
    TensorProduct.mk R⟦X⟧ S⟦X⟧ U 1

@[simp] theorem relQuotientCoefficientsMap_mk (x : L.toSubmodule) :
    relQuotientCoefficientsMap hf h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨f x, L.apply_mem_extendCoefficients hf x.property⟩ :
        (L.extendCoefficients hf).toSubmodule) := by
  have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  change relQuotientBaseChangeEquiv (B' := S⟦X⟧) T hf h
    ((1 : S⟦X⟧) ⊗ₜ Submodule.Quotient.mk x) = _
  rw [relQuotientBaseChangeEquiv_tmul_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (one_smul _ _))

variable [Module R M] [IsScalarTower R R⟦X⟧ M] [Module S N] [IsScalarTower S S⟦X⟧ N]

local instance [Module R N] [IsScalarTower R S N] : IsScalarTower R S⟦X⟧ N :=
  .to₁₃₄ R S S⟦X⟧ N

local instance [Module R N] [IsScalarTower R S N] :
    IsScalarTower R R⟦X⟧ V := by
  have := IsScalarTower.to₁₃₄ R S S⟦X⟧ N
  have := IsScalarTower.to₁₂₄ R R⟦X⟧ S⟦X⟧ N
  infer_instance

/-- At the level of finite jets the induced map extends the coefficients
over the ground ring itself. -/
theorem isBaseChange_relQuotientCoefficientsMap [Module R N] [IsScalarTower R S N] :
    IsBaseChange S ((relQuotientCoefficientsMap hf h).restrictScalars R) := by
  have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  rw [LinearMap.isBaseChange_restrictScalars_iff_of_isTorsion'_X _
    (isTorsion'_relQuotient T L K)]
  exact IsBaseChange.of_equiv (relQuotientBaseChangeEquiv (B' := S⟦X⟧) T hf h) fun _ ↦ rfl

/-- Extension on an interval of lattices is tensoring the interval
over the coefficient ring. -/
def relQuotientCoefficientsEquiv (h : K ≤ L) : S ⊗[R] U ≃ₗ[S] V := by
  let := Module.compHom N (algebraMap R S)
  have := IsScalarTower.of_compHom R S N
  exact (isBaseChange_relQuotientCoefficientsMap hf h).equiv

@[simp] theorem relQuotientCoefficientsEquiv_tmul (s : S) (y : U) :
    relQuotientCoefficientsEquiv hf h (s ⊗ₜ[R] y) = s • relQuotientCoefficientsMap hf h y := by
  let := Module.compHom N (algebraMap R S)
  have := IsScalarTower.of_compHom R S N
  rw [relQuotientCoefficientsEquiv, IsBaseChange.equiv_tmul, LinearMap.restrictScalars_apply]

@[simp] theorem relQuotientCoefficientsEquiv_symm_relQuotientCoefficientsMap (y : U) :
    (relQuotientCoefficientsEquiv hf h).symm (relQuotientCoefficientsMap hf h y) =
      (1 : S) ⊗ₜ[R] y := by
  rw [LinearEquiv.symm_apply_eq, relQuotientCoefficientsEquiv_tmul, one_smul]

@[simp] theorem relQuotientCoefficientsEquiv_symm_mk (x : L.toSubmodule) :
    (relQuotientCoefficientsEquiv hf h).symm
      (Submodule.Quotient.mk (⟨f x, L.apply_mem_extendCoefficients hf x.property⟩ :
        (L.extendCoefficients hf).toSubmodule)) = (1 : S) ⊗ₜ[R] Submodule.Quotient.mk x := by
  rw [← relQuotientCoefficientsMap_mk hf h x,
    relQuotientCoefficientsEquiv_symm_relQuotientCoefficientsMap]

theorem relQuotientCoefficientsEquiv_tmul_mk (s : S) (x : L.toSubmodule) :
    relQuotientCoefficientsEquiv hf h (s ⊗ₜ Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨s • f x, Submodule.smul_of_tower_mem _
        s (L.apply_mem_extendCoefficients hf x.property)⟩ :
        (L.extendCoefficients hf).toSubmodule) := by
  rw [relQuotientCoefficientsEquiv_tmul, relQuotientCoefficientsMap_mk]
  rfl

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
  refine le_antisymm (sup_le he hw) fun x hx ↦ ?_
  let e := relQuotientCoefficientsEquiv hf h
  let A := (W.comap P.subtype).map ((Q.comap P.subtype).mkQ)
  have ha (z : S ⊗[R] U) : e z ∈ A := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add]; exact A.add_mem hz hw
    | tmul s y =>
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hy : s • f y ∈ W := W.smul_mem s (subset_span ⟨y, y.property, rfl⟩)
      exact ⟨⟨_, hw hy⟩, hy, (relQuotientCoefficientsEquiv_tmul_mk hf h s y).symm⟩
  let y : P := ⟨x, hx⟩
  obtain ⟨z, hz⟩ := e.surjective (Submodule.Quotient.mk y)
  obtain ⟨w, hw', hwz⟩ := ha z
  have hy : x - w.val ∈ Q := (Submodule.Quotient.eq (Q.comap P.subtype)).mp
    (hwz.trans hz).symm
  exact Submodule.mem_sup.mpr ⟨_, hy, w.val, hw', sub_add_cancel _ _⟩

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
