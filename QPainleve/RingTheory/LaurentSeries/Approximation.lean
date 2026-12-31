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

/-- Each principal part of a vector in the series span has a representative
in the original Laurent polynomial submodule. -/
theorem exists_sub_mem_of_mem_laurentSeries_span {x : M}
    (hx : x ∈ span R⸨X⸩ (Q : Set M)) : ∃ y ∈ Q, x - y ∈ L := by
  suffices ∀ c : R⸨X⸩, ∃ y ∈ Q, c • x - y ∈ L by simpa using this 1
  induction hx using span_induction with
  | zero => exact fun _ ↦ ⟨0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    intro c
    obtain ⟨a, ha, ha'⟩ := hx c
    obtain ⟨b, hb, hb'⟩ := hy c
    exact ⟨a + b, Q.add_mem ha hb, by rw [smul_add, add_sub_add_comm]; exact L.add_mem ha' hb'⟩
  | smul a x _ hx =>
    intro c
    rw [smul_smul]
    exact hx _
  | mem x hx =>
    intro c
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
    exact L.smul_mem a hy

/-- Representatives may be chosen at any prescribed precision. -/
theorem exists_sub_mem_unitX_zpow_smul_of_mem_laurentSeries_span {x : M}
    (hx : x ∈ span R⸨X⸩ (Q : Set M)) (n : ℤ) :
    ∃ y ∈ Q, x - y ∈ (unitX : R⸨X⸩ˣ) ^ n • L := by
  let z := (unitX : R⸨X⸩ˣ) ^ n
  obtain ⟨y, hy, he⟩ := exists_sub_mem_of_mem_laurentSeries_span h
    ((span R⸨X⸩ (Q : Set M)).smul_mem (z⁻¹ : R⸨X⸩ˣ).val hx)
  refine ⟨z • y, unitX_zpow_smul_mem hy n, ?_⟩
  refine (mem_smul_pointwise_iff_exists _ z L).mpr ⟨z⁻¹ • x - y, he, ?_⟩
  rw [smul_sub, smul_inv_smul]

end Submodule
