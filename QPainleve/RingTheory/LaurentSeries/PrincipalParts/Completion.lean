/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdicCompletion.Preimage
public import QPainleve.RingTheory.LaurentSeries.Polynomial.Submodule
public import QPainleve.RingTheory.PowerSeries.Completion
import QPainleve.Algebra.Polynomial.Laurent.Action
import QPainleve.RingTheory.LaurentSeries.Approximation

/-!
# Recovering a power series lattice by completing Laurent sections

The expansion may have a kernel. The source of the comparison is
completed as a polynomial module in the local parameter. In particular
one can use the inverse variable on the chart at infinity.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries LaurentPolynomial Polynomial Pointwise
open LaurentPolynomial Submodule Function TauCeti.LaurentSeries

attribute [local instance] QPainleve.laurentPolynomial_isScalarTower_of_laurentSeries

namespace LinearMap

variable {R W M : Type*} [CommRing R] [AddCommGroup W]
    [Module R[X] W] [Module R[T;T⁻¹] W] [IsScalarTower R[X] R[T;T⁻¹] W]
    [AddCommGroup M] [Module R[X] M] [Module R[T;T⁻¹] M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M]
    [IsScalarTower R[X] R⟦X⟧ M] [IsScalarTower R[T;T⁻¹] R⸨X⸩ M]
    [IsScalarTower R⟦X⟧ R⸨X⸩ M] (f : W →ₗ[R[T;T⁻¹]] M) {L : Submodule R⟦X⟧ M}
    (h : span R⸨X⸩ (L : Set M) = span R⸨X⸩ (Set.range f))

local notation "X₀" => (Polynomial.X : R[X])
local notation "I" => Ideal.span {X₀}
local notation "P" => Submodule.restrictScalars R[X] L
local notation "j" => LinearMap.restrictScalars R[X] f

local notation "bijX(" V ")" => QPainleve.laurentPolynomial_X_smul_bijective (R := R) V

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
  (j).bijective_quotSMulTop_map_submoduleComap
    bijX(W).2 bijX(M).1 (f.restrictScalars_le_range_sup_X_smul h) n

/-- The restricted expansion induces a bijection on completions without
assuming that the lattice itself is complete. -/
theorem bijective_adicCompletion_map_laurentPreimage :
    Bijective (AdicCompletion.map I ((j).submoduleComap (P))) :=
  (j).bijective_adicCompletion_map_submoduleComap
    bijX(W).2 bijX(M).1 (f.restrictScalars_le_range_sup_X_smul h)

variable [hL : IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) L]

/-- The polynomial preimage of a complete lattice has that lattice
as its parameter-adic completion. -/
def laurentCompletionEquiv :
    AdicCompletion I ((P).comap j) ≃ₗ[R[X]] P := by
  have := (IsAdicComplete.span_powerSeries_X_iff R (P)).mp hL
  exact (j).adicCompletionComapEquiv bijX(W).2
    bijX(M).1 (f.restrictScalars_le_range_sup_X_smul h)

@[simp] theorem laurentCompletionEquiv_of (x : (P).comap j) :
    (f.laurentCompletionEquiv h (AdicCompletion.of _ _ x) : M) = f x := by
  have := (IsAdicComplete.span_powerSeries_X_iff R (P)).mp hL
  exact congrArg Subtype.val ((j).adicCompletionComapEquiv_of bijX(W).2
    bijX(M).1 (f.restrictScalars_le_range_sup_X_smul h) x)

@[simp] theorem of_laurentCompletionEquiv (x : AdicCompletion I ((P).comap j)) :
    AdicCompletion.of I (P) (f.laurentCompletionEquiv h x) =
      AdicCompletion.map I ((j).submoduleComap (P)) x := by
  have := (IsAdicComplete.span_powerSeries_X_iff R (P)).mp hL
  exact (j).of_adicCompletionComapEquiv bijX(W).2
    bijX(M).1 (f.restrictScalars_le_range_sup_X_smul h) x

/-- Completing a map of Laurent preimages recovers the prescribed map
of lattices whenever their restrictions to sections agree. -/
theorem laurentCompletionEquiv_map {V N : Type*}
    [AddCommGroup V] [Module R[X] V] [Module R[T;T⁻¹] V] [IsScalarTower R[X] R[T;T⁻¹] V]
    [AddCommGroup N] [Module R[X] N] [Module R[T;T⁻¹] N]
    [Module R⟦X⟧ N] [Module R⸨X⸩ N]
    [IsScalarTower R[X] R⟦X⟧ N] [IsScalarTower R[T;T⁻¹] R⸨X⸩ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    {f' : V →ₗ[R[T;T⁻¹]] N} {K : Submodule R⟦X⟧ N}
    [hK : IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) K]
    (h' : span R⸨X⸩ (K : Set N) = span R⸨X⸩ (Set.range f'))
    (u : (P).comap j →ₗ[R[X]] (K.restrictScalars R[X]).comap (f'.restrictScalars R[X]))
    (b : (P) →ₗ[R[X]] K.restrictScalars R[X])
    (he : ∀ x : (P).comap j, f' (u x) = (b ⟨f x, x.property⟩ : N))
    (x : AdicCompletion I ((P).comap j)) :
    f'.laurentCompletionEquiv h' (AdicCompletion.map I u x) = b (f.laurentCompletionEquiv h x) := by
  have := (IsAdicComplete.span_powerSeries_X_iff R (P)).mp hL
  have := (IsAdicComplete.span_powerSeries_X_iff R (K.restrictScalars R[X])).mp hK
  exact (j).adicCompletionComapEquiv_map bijX(W).2
    bijX(M).1 (f.restrictScalars_le_range_sup_X_smul h)
    bijX(V).2 bijX(N).1
    (f'.restrictScalars_le_range_sup_X_smul h') u b he x

end LinearMap
