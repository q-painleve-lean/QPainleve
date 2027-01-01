/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Lattice

/-! # Bounds for Laurent coefficients on a lattice -/

public section

open scoped LaurentSeries PowerSeries Pointwise
open TauCeti.LaurentSeries Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R⟦X⟧ M] [Module R⸨X⸩ M]
    [IsScalarTower R⟦X⟧ R⸨X⸩ M] {L : Submodule R⟦X⟧ M}

/-- A linear functional on a punctured module has a uniform lower
bound on the exponents appearing on a finitely generated submodule.
Translating the submodule translates the bound by the same amount. -/
theorem Submodule.FG.exists_forall_coeff_eq_zero_on_zpow_smul (h : L.FG)
    (l : M →ₗ[R⸨X⸩] R⸨X⸩) :
    ∃ c : ℤ, ∀ n k : ℤ, k < c + n → ∀ x ∈ (unitX : R⸨X⸩ˣ) ^ n • L, (l x).coeff k = 0 := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨c, hc⟩ := exists_forall_mem_lattice R (fun y : s ↦ l y)
  have he : L ≤ (span R⟦X⟧ {(HahnSeries.single c 1 : R⸨X⸩)}).comap
      (l.restrictScalars R⟦X⟧) := by
    rw [← hs]
    exact span_le.mpr fun y hy ↦ mem_lattice_iff_mem_span_singleton.mp (hc ⟨y, hy⟩)
  refine ⟨c, fun n k hk x hx ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [Units.smul_def, map_smul, smul_eq_mul, val_unitX_zpow, HahnSeries.coeff_single_mul, one_mul]
  exact coeff_eq_zero_of_mem_lattice (R := R)
    (mem_lattice_iff_mem_span_singleton.mpr (he hy)) (by omega)
