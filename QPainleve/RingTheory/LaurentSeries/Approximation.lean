/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import TauCeti.RingTheory.LaurentSeries.Basic
import QPainleve.RingTheory.Localization.Away.LatticeOrder

/-!
# Laurent approximation inside a submodule

In a Laurent series module over a commutative ring, the span of a Laurent
polynomial submodule can be approximated by its own elements to arbitrary
order. It suffices that the power series lattice span every generator.
-/

public section

open scoped LaurentSeries PowerSeries LaurentPolynomial Pointwise
open LaurentSeries LaurentPolynomial TauCeti.LaurentSeries

namespace Submodule

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R⸨X⸩ M] [Module R[T;T⁻¹] M] [IsScalarTower R[T;T⁻¹] R⸨X⸩ M]
    {Q : Submodule R[T;T⁻¹] M}

/-- A Laurent polynomial submodule is closed under every power of the
series variable, including negative powers. -/
theorem unitX_zpow_smul_mem {x : M} (hx : x ∈ Q) (n : ℤ) :
    (unitX : R⸨X⸩ˣ) ^ n • x ∈ Q := by
  have h := Q.smul_mem (T n) hx
  rwa [← algebraMap_smul R⸨X⸩, algebraMap_eq_toLaurentSeries, toLaurentSeries_T,
    ← val_unitX_zpow] at h

end

variable {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R⸨X⸩ M] [Module R[T;T⁻¹] M] [IsScalarTower R[T;T⁻¹] R⸨X⸩ M]
    {Q : Submodule R[T;T⁻¹] M}
    [Module R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M] {L : Submodule R⟦X⟧ M}
    (h : (Q : Set M) ⊆ span R⸨X⸩ (L : Set M))

include h

variable (Q) in
/-- The error in Laurent approximation can be chosen in the power series
span of the vectors of the original polynomial module lying in the lattice. -/
theorem exists_sub_mem_span_inter_of_mem_laurentSeries_span {x : M}
    (hx : x ∈ span R⸨X⸩ (Q : Set M)) :
    ∃ y ∈ Q, x - y ∈ span R⟦X⟧ ((Q : Set M) ∩ L) := by
  let P := span R⟦X⟧ ((Q : Set M) ∩ L)
  induction hx using Submodule.closure_induction with
  | zero => exact ⟨0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, ha'⟩ := hx
    obtain ⟨b, hb, hb'⟩ := hy
    exact ⟨a + b, Q.add_mem ha hb, by rw [add_sub_add_comm]; exact P.add_mem ha' hb'⟩
  | smul_mem c x hx =>
    have hz : (↑(unitX : R⸨X⸩ˣ) : R⸨X⸩) = algebraMap R⟦X⟧ R⸨X⸩ PowerSeries.X :=
      congrArg Units.val algebraMap_isUnit_X_unit_eq_unitX.symm
    obtain ⟨i, hi⟩ := (fg_span_singleton (R := R⟦X⟧) x).exists_le_zpow_smul (Q := L) hz
      ((span_singleton_le_iff_mem x ((span R⸨X⸩ (L : Set M)).restrictScalars R⟦X⟧)).mpr (h hx))
    obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ L).mp
      (hi (mem_span_singleton_self x))
    have hq : y ∈ Q := by simpa using unitX_zpow_smul_mem (Q := Q) hx (-i)
    let d := c * (↑((unitX : R⸨X⸩ˣ) ^ i) : R⸨X⸩)
    obtain ⟨a, ha⟩ := sub_truncLT_zero_mem_range_ofPowerSeries d
    refine ⟨LaurentSeries.trunc 0 d • y, Q.smul_mem _ hq, ?_⟩
    rw [Units.smul_def, smul_smul, ← algebraMap_smul R⸨X⸩ (LaurentSeries.trunc 0 d),
      ← sub_smul, algebraMap_eq_toLaurentSeries, toLaurentSeries_trunc, ← ha]
    rw [← coe_algebraMap, algebraMap_smul]
    exact P.smul_mem a (subset_span ⟨hq, hy⟩)

/-- Each principal part of a vector in the series span has a representative
in the original Laurent polynomial submodule. -/
theorem exists_sub_mem_of_mem_laurentSeries_span {x : M}
    (hx : x ∈ span R⸨X⸩ (Q : Set M)) : ∃ y ∈ Q, x - y ∈ L := by
  obtain ⟨y, hy, hv⟩ := Q.exists_sub_mem_span_inter_of_mem_laurentSeries_span h hx
  exact ⟨y, hy, span_le.mpr Set.inter_subset_right hv⟩

variable (Q) in
/-- Intersecting with a power series lattice commutes with passing from
Laurent polynomials to series, provided the lattice spans the generators.
Neither module needs to be finitely generated. -/
theorem span_inter_eq_restrictScalars_inf :
    span R⟦X⟧ ((Q : Set M) ∩ L) = (span R⸨X⸩ (Q : Set M)).restrictScalars R⟦X⟧ ⊓ L := by
  have he : span R⟦X⟧ ((Q : Set M) ∩ L) ≤ L := span_le.mpr Set.inter_subset_right
  refine le_antisymm (le_inf (span_le.mpr fun _ hx ↦ subset_span hx.1) he) ?_
  intro x hx
  obtain ⟨y, hy, hv⟩ := Q.exists_sub_mem_span_inter_of_mem_laurentSeries_span h hx.1
  have hl : y ∈ L := by simpa using L.sub_mem hx.2 (he hv)
  exact (sub_add_cancel x y) ▸ add_mem hv (subset_span ⟨hy, hl⟩)

/-- Representatives may be chosen at any prescribed precision. -/
theorem exists_sub_mem_unitX_zpow_smul_of_mem_laurentSeries_span {x : M}
    (hx : x ∈ span R⸨X⸩ (Q : Set M)) (n : ℤ) :
    ∃ y ∈ Q, x - y ∈ (unitX : R⸨X⸩ˣ) ^ n • L := by
  let z := (unitX : R⸨X⸩ˣ) ^ n
  obtain ⟨y, hy, he⟩ := exists_sub_mem_of_mem_laurentSeries_span h
    ((span R⸨X⸩ (Q : Set M)).smul_mem (z⁻¹ : R⸨X⸩ˣ).val hx)
  refine ⟨z • y, unitX_zpow_smul_mem hy n, ?_⟩
  apply (mem_pointwise_smul_iff_inv_smul_mem (g := z) (N := L)).mpr
  rwa [smul_sub, inv_smul_smul]

end Submodule
