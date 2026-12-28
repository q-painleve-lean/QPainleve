/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Basic
public import QPainleve.RingTheory.LaurentSeries.EndpointBlock.Filtration

/-! # Lattice slope of the explicit cyclic endpoint block -/

public section

open scoped LaurentSeries PowerSeries Pointwise
open TauCeti.LaurentSeries QPainleve.LaurentSeries
open LinearMap (vanishingStep)

namespace QPainleve.EndpointBlock

variable {R : Type*} [CommRing R] {m : ℕ} [NeZero m]

local notation "V" => (ZMod m → R⸨X⸩)

/-- At the zero cutoff, all residue coordinates are ordinary power series. -/
theorem mem_step_zero_iff (x : V) :
    x ∈ vanishingStep (degreeCoeff R m) 0 ↔ ∀ i, x i ∈ lattice R R 0 := by
  rw [LinearMap.mem_vanishingStep]
  refine ⟨fun h i ↦ mem_lattice_iff.mpr fun k hk ↦ ?_, fun h n hn ↦
    degreeCoeff_eq_zero_of_mem_lattice h (by simpa using hn)⟩
  have hm : 0 < (m : ℤ) := by exact_mod_cast NeZero.pos m
  have hi : (i.val : ℤ) < m := by exact_mod_cast i.val_lt
  rw [← degreeCoeff_val_add_mul]
  exact h _ (by have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hm.le; omega)

/-- The explicit cyclic block has the claimed lattice slope. Its arrow
weights need no separation and the translation is independent of the
choice of integral exponents. -/
theorem hasLatticeSlope_frobenius (p τ : Rˣ) (a ℓ n : ℤ) :
    HasLatticeSlope R (frobenius m p τ a ℓ n) ((a : ℚ) / m) := by
  let L : (ZMod m → R⟦X⟧) →ₗ[R⟦X⟧] V :=
    LinearMap.piMap fun _ ↦ Algebra.linearMap R⟦X⟧ R⸨X⸩
  have hi : Function.Injective L := fun x y h ↦
    funext fun i ↦ HahnSeries.ofPowerSeries_injective (congrFun h i)
  have he : (LinearMap.range L : Set V) = ↑(vanishingStep (degreeCoeff R m) 0) := by
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_step_zero_iff]
    constructor
    · rintro ⟨y, rfl⟩ i
      exact coe_powerSeries_mem_lattice_zero (y i)
    · intro hx
      choose y hy using fun i ↦ mem_lattice_zero_iff.mp (hx i)
      exact ⟨y, funext hy⟩
  have hsp : Submodule.span R⸨X⸩ (LinearMap.range L : Set V) = ⊤ := by
    rw [he, eq_top_iff, ← (Pi.basisFun R⸨X⸩ (ZMod m)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    rw [SetLike.mem_coe, mem_step_zero_iff]
    intro j
    rw [Pi.basisFun_apply]
    by_cases hj : j = i
    · subst j
      simpa using coe_powerSeries_mem_lattice_zero (1 : R⟦X⟧)
    · simp [Pi.single_eq_of_ne hj]
  let e := LinearEquiv.ofInjective L hi
  have := Module.Free.of_equiv e
  have := Module.Finite.of_surjective e.toLinearMap e.surjective
  refine HasLatticeSlope.of_rescale (NeZero.pos m) hsp (frobenius_smul p τ a ℓ n) ?_
  change _ = (unitX : R⸨X⸩ˣ) ^ a • (LinearMap.range L : Set V)
  rw [he]
  let P (i : ℤ) := (vanishingStep (degreeCoeff R m) i : Set V)
  have ht (i : ℤ) : (frobenius m p τ a ℓ n)^[1] '' P i = P (i + a) := by
    rw [Function.iterate_one]
    ext x
    obtain ⟨y, rfl⟩ := (frobenius m p τ a ℓ n).surjective x
    rw [(frobenius m p τ a ℓ n).injective.mem_set_image]
    exact (frobenius_mem_step_iff p τ a ℓ n i y).symm
  have h := Set.image_iterate_of_shift ht m 0
  rw [one_mul] at h
  rw [h]
  ext x
  obtain ⟨y, rfl⟩ := MulAction.surjective ((unitX : R⸨X⸩ˣ) ^ a) x
  rw [Set.smul_mem_smul_set_iff]
  exact unitX_smul_mem_step_iff 0 a y

end QPainleve.EndpointBlock
