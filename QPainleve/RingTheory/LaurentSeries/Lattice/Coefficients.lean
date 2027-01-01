/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.ScalarTower
public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.RingTheory.LaurentSeries.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import QPainleve.Algebra.Module.ProjectiveLattice.Torsion
import QPainleve.RingTheory.LaurentSeries.Localization
import QPainleve.RingTheory.PowerSeries.BaseChange
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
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

section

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
  QPainleve.LaurentSeries.isScalarTower_of_powerSeries_map

variable {L K : ProjectiveLattice R⟦X⟧ R⸨X⸩ M} (h : K ≤ L)
    [Module R M] [IsScalarTower R R⟦X⟧ M] [Module S N] [IsScalarTower S S⟦X⟧ N]

local instance [Module R N] [IsScalarTower R S N] : IsScalarTower R S⟦X⟧ N :=
  .to₁₃₄ R S S⟦X⟧ N

local instance [Module R N] [IsScalarTower R S N] {P Q : Submodule S⟦X⟧ N} :
    IsScalarTower R R⟦X⟧ (P.Subquotient Q) := by
  have := IsScalarTower.to₁₃₄ R S S⟦X⟧ N
  have := IsScalarTower.to₁₂₄ R R⟦X⟧ S⟦X⟧ N
  infer_instance

include hf h in
/-- At the level of finite jets the induced subquotient map extends the
coefficients over the ground ring itself. -/
theorem isBaseChange_toSpanSubquotient
    [Module R N] [IsScalarTower R S N] :
    letI := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
    IsBaseChange S ((toSpanSubquotient S⟦X⟧ (f.restrictScalars R⟦X⟧)
      L.toSubmodule K.toSubmodule).restrictScalars R) := by
  let := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  rw [LinearMap.isBaseChange_restrictScalars_iff_of_isTorsion'_X _
    (isTorsion'_relQuotient T L K)]
  let eQ : (L.baseChange S⟦X⟧ T hf).RelQuotient (K.baseChange S⟦X⟧ T hf) ≃ₗ[S⟦X⟧]
      (span S⟦X⟧ (f.restrictScalars R⟦X⟧ '' L.toSubmodule)).Subquotient
        (span S⟦X⟧ (f.restrictScalars R⟦X⟧ '' K.toSubmodule)) :=
    Submodule.subquotientEquivOfEq _ _ _ _
      (toSubmodule_baseChange T hf K) (toSubmodule_baseChange T hf L)
  refine IsBaseChange.of_equiv ((relQuotientBaseChangeEquiv (B' := S⟦X⟧) T hf h).trans eQ) ?_
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [LinearEquiv.trans_apply, relQuotientBaseChangeEquiv_tmul_mk, toSpanSubquotient_mk]
  unfold eQ
  erw [Submodule.subquotientEquivOfEq_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (one_smul _ _))

end

section

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R⟦X⟧ M]
    [AddCommMonoid N] [Module S N] [Module S⟦X⟧ N] [IsScalarTower S S⟦X⟧ N]
    [Module R⟦X⟧ N] [IsScalarTower R⟦X⟧ S⟦X⟧ N]

/-- Modulo an extended submodule whose quotient is `X`-power torsion,
coefficient-linear combinations of the upper submodule suffice. This need
not hold with the lower submodule omitted. -/
theorem sup_span_image_eq_restrictScalars_span {f : M →ₗ[R⟦X⟧] N}
    {K L : Submodule R⟦X⟧ M} (h : K ≤ L)
    (ht : ∀ x ∈ L, ∃ n : ℕ, (PowerSeries.X : R⟦X⟧) ^ n • x ∈ K) :
    (span S⟦X⟧ (f '' (K : Set M))).restrictScalars S ⊔ span S (f '' (L : Set M)) =
      (span S⟦X⟧ (f '' (L : Set M))).restrictScalars S := by
  refine le_antisymm
    (sup_le (span_mono (Set.image_mono h)) (Submodule.span_le_restrictScalars S S⟦X⟧ (f '' L))) ?_
  intro y hy
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_span_set.mp hy
  refine sum_mem fun z hz ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hc hz
  obtain ⟨n, hxn⟩ := ht x hx
  dsimp only
  rw [PowerSeries.eq_shift_mul_X_pow_add_trunc n (c (f x)), add_smul]
  refine add_mem (mem_sup_left ?_) (mem_sup_right ?_)
  · rw [mul_smul, ← PowerSeries.algebraMap_X (A := R), ← map_pow,
      IsScalarTower.algebraMap_smul, ← map_smul]
    exact (span S⟦X⟧ (f '' (K : Set M))).smul_mem _ (subset_span ⟨_, hxn, rfl⟩)
  · have htr : (((c (f x)).trunc n : Polynomial S) : S⟦X⟧) =
        ∑ i ∈ Finset.range n,
          PowerSeries.C (PowerSeries.coeff i (c (f x))) * PowerSeries.X ^ i := by
      ext j
      simp [Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_X_pow]
    rw [htr, Finset.sum_smul]
    refine sum_mem fun i _ ↦ ?_
    rw [mul_smul, ← PowerSeries.algebraMap_X (A := R), ← map_pow,
      IsScalarTower.algebraMap_smul, ← map_smul, ← PowerSeries.algebraMap_eq,
      IsScalarTower.algebraMap_smul]
    exact (span S (f '' (L : Set M))).smul_mem _ (subset_span ⟨_, L.smul_mem _ hx, rfl⟩)

end

end TauCeti.ProjectiveLattice
