/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Basic
public import QPainleve.RingTheory.LaurentSeries.EndpointBlock.Filtration
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.Algebra.Module.ProjectiveLattice

/-! # Lattice slope of the explicit cyclic endpoint block -/

public section

open scoped LaurentSeries PowerSeries Pointwise
open TauCeti.LaurentSeries QPainleve.LaurentSeries
open LinearMap (vanishingStep)

namespace QPainleve.EndpointBlock

variable {R : Type*} [CommRing R] {m : ℕ} [NeZero m]

local notation "V" => (ZMod m → R⸨X⸩)

/-- The explicit cyclic block has the claimed lattice slope. Its arrow
weights need no separation and the translation is independent of the
choice of integral exponents. -/
theorem hasLatticeSlope_frobenius (p τ : Rˣ) (a ℓ n : ℤ) :
    HasLatticeSlope R (frobenius m p τ a ℓ n) ((a : ℚ) / m) := by
  let L := TauCeti.ProjectiveLattice.standard R⟦X⟧ R⸨X⸩ (ZMod m)
  have he : (L.toSubmodule : Set V) = ↑(vanishingStep (degreeCoeff R m) 0) := by
    ext x
    have h := mem_step_mul_iff 0 x
    rw [mul_zero] at h
    change x ∈ L ↔ x ∈ vanishingStep (degreeCoeff R m) 0
    rw [h, TauCeti.ProjectiveLattice.mem_standard]
    simp only [Set.mem_range, mem_lattice_zero_iff, LaurentSeries.coe_algebraMap]
  have hc := IsAdicComplete.of_finite_projective (Ideal.span {(PowerSeries.X : R⟦X⟧)})
    L.toSubmodule
  refine HasLatticeSlope.of_rescale (NeZero.pos m) L.fg hc.toIsHausdorff L.span_eq_top
    (frobenius_smul p τ a ℓ n) ?_
  change _ = (unitX : R⸨X⸩ˣ) ^ a • (L.toSubmodule : Set V)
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
