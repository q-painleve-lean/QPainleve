/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdicCompletion.Preimage
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
import QPainleve.Algebra.Polynomial.Laurent.Action
import QPainleve.RingTheory.LaurentSeries.Approximation
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Recovering a power series lattice by completing Laurent sections

The expansion may have a kernel. The source of the comparison is
completed as a polynomial module in the local parameter. In particular
one can use the inverse variable on the chart at infinity.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries LaurentPolynomial Polynomial Pointwise
open LaurentPolynomial Submodule Function TauCeti.LaurentSeries

/-- Polynomial scalars compatible with power series are also compatible
with Laurent polynomial scalars on a Laurent series module. -/
theorem LaurentPolynomial.isScalarTower_of_laurentSeries (R V : Type*) [CommSemiring R]
    [AddCommMonoid V] [Module R[X] V] [Module R[T;T⁻¹] V] [Module R⟦X⟧ V] [Module R⸨X⸩ V]
    [IsScalarTower R[X] R⟦X⟧ V] [IsScalarTower R⟦X⟧ R⸨X⸩ V]
    [IsScalarTower R[T;T⁻¹] R⸨X⸩ V] : IsScalarTower R[X] R[T;T⁻¹] V := by
  have : IsScalarTower R[X] R⟦X⟧ R⸨X⸩ := .of_algebraMap_eq fun p ↦ by simp; rfl
  have := IsScalarTower.to₁₃₄ R[X] R⟦X⟧ R⸨X⸩ V
  exact IsScalarTower.to₁₂₄ R[X] R[T;T⁻¹] R⸨X⸩ V

namespace LinearMap

variable {R W M : Type*} [CommRing R] [AddCommGroup W]
    [Module R[X] W] [Module R[T;T⁻¹] W] [IsScalarTower R[X] R[T;T⁻¹] W]
    [AddCommGroup M] [Module R[X] M] [Module R[T;T⁻¹] M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R[X] R[T;T⁻¹] M]
    [IsScalarTower R[X] R⟦X⟧ M] [IsScalarTower R[T;T⁻¹] R⸨X⸩ M]
    [IsScalarTower R⟦X⟧ R⸨X⸩ M] {f : W →ₗ[R[T;T⁻¹]] M} {L : Submodule R⟦X⟧ M}
    (h : span R⸨X⸩ (L : Set M) = span R⸨X⸩ (Set.range f))

local notation "X₀" => (Polynomial.X : R[X])
local notation "I" => Ideal.span {X₀}
local notation "P" => Submodule.restrictScalars R[X] L
local notation "j" => LinearMap.restrictScalars R[X] f

include h

/-- Approximation inside the lattice at its first nontrivial jet. -/
theorem restrictScalars_le_range_sup_X_smul :
    P ≤ range (j) ⊔ X₀ • P := by
  intro x hx
  obtain ⟨y, hy, hv⟩ := exists_sub_mem_unitX_zpow_smul_of_mem_laurentSeries_span
    (Q := range f) (L := L) (by rw [h, coe_range]; exact subset_span)
    (x := x) (by rw [coe_range, ← h]; exact subset_span hx) 1
  rw [zpow_one] at hv
  obtain ⟨z, hz, hez⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hv
  refine mem_sup.mpr ⟨y, hy, x - y, (mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨z, hz, ?_⟩, add_sub_cancel ..⟩
  rw [← hez, ← IsScalarTower.algebraMap_smul R⟦X⟧ X₀, Units.smul_def,
    ← IsScalarTower.algebraMap_smul R⸨X⸩ (algebraMap _ _ X₀)]
  rw [PowerSeries.algebraMap_apply', Polynomial.coe_X, PowerSeries.map_X]
  rw [val_unitX, LaurentSeries.coe_algebraMap, PowerSeries.coe_X]

/-- Laurent expansion identifies all polynomial reductions of the
preimage with those of the lattice, even without completeness. -/
theorem bijective_quotSMulTop_map_laurentPreimage (n : ℕ) :
    Bijective (QuotSMulTop.map (X₀ ^ n) ((j).submoduleComap (P))) :=
  bijective_quotSMulTop_map_submoduleComap (bijective_X_smul (R := R) W).2
    (bijective_X_smul (R := R) M).1 (restrictScalars_le_range_sup_X_smul h) n

variable [IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) L]

omit h [Module R[T;T⁻¹] M] [Module R⸨X⸩ M] [IsScalarTower R[X] R[T;T⁻¹] M]
  [IsScalarTower R[T;T⁻¹] R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M] in
private theorem complete_restrictScalars : IsAdicComplete I (P) := by
  apply (IsAdicComplete.span_algebraMap_iff (S := R⟦X⟧) X₀).mp
  rw [PowerSeries.algebraMap_apply', Polynomial.coe_X, PowerSeries.map_X]
  exact (inferInstance : IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) L)

/-- The polynomial preimage of a complete lattice has that lattice
as its parameter-adic completion. -/
def laurentCompletionEquiv :
    AdicCompletion I ((P).comap j) ≃ₗ[R[X]] P := by
  have := complete_restrictScalars (L := L)
  exact adicCompletionComapEquiv (bijective_X_smul (R := R) W).2
    (bijective_X_smul (R := R) M).1 (restrictScalars_le_range_sup_X_smul h)

@[simp] theorem laurentCompletionEquiv_of (x : (P).comap j) :
    (laurentCompletionEquiv h (AdicCompletion.of _ _ x) : M) = f x := by
  have := complete_restrictScalars (L := L)
  exact congrArg Subtype.val (adicCompletionComapEquiv_of (bijective_X_smul (R := R) W).2
    (bijective_X_smul (R := R) M).1 (restrictScalars_le_range_sup_X_smul h) x)

/-- Completing a map of Laurent preimages recovers the prescribed map
of lattices whenever their restrictions to sections agree. -/
theorem laurentCompletionEquiv_map {V N : Type*}
    [AddCommGroup V] [Module R[X] V] [Module R[T;T⁻¹] V] [IsScalarTower R[X] R[T;T⁻¹] V]
    [AddCommGroup N] [Module R[X] N] [Module R[T;T⁻¹] N]
    [Module R⟦X⟧ N] [Module R⸨X⸩ N] [IsScalarTower R[X] R[T;T⁻¹] N]
    [IsScalarTower R[X] R⟦X⟧ N] [IsScalarTower R[T;T⁻¹] R⸨X⸩ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    {f' : V →ₗ[R[T;T⁻¹]] N} {K : Submodule R⟦X⟧ N}
    [IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) K]
    (h' : span R⸨X⸩ (K : Set N) = span R⸨X⸩ (Set.range f'))
    (u : (P).comap j →ₗ[R[X]] (K.restrictScalars R[X]).comap (f'.restrictScalars R[X]))
    (b : (P) →ₗ[R[X]] K.restrictScalars R[X])
    (he : ∀ x : (P).comap j, f' (u x) = (b ⟨f x, x.property⟩ : N))
    (x : AdicCompletion I ((P).comap j)) :
    laurentCompletionEquiv h' (AdicCompletion.map I u x) = b (laurentCompletionEquiv h x) := by
  have := complete_restrictScalars (L := L)
  have := complete_restrictScalars (L := K)
  exact adicCompletionComapEquiv_map (bijective_X_smul (R := R) W).2
    (bijective_X_smul (R := R) M).1 (restrictScalars_le_range_sup_X_smul h)
    (bijective_X_smul (R := R) V).2 (bijective_X_smul (R := R) N).1
    (restrictScalars_le_range_sup_X_smul h') u b he x

end LinearMap
