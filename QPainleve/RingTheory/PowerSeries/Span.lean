/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RingTheory.PowerSeries.Operator

/-! # Power series spans modulo `X`-power torsion submodules -/

public section

open scoped PowerSeries
open Submodule

namespace PowerSeries

section Semiring

variable {S N : Type*} [CommSemiring S] [AddCommMonoid N]
    [Module S N] [Module S⟦X⟧ N] [IsScalarTower S S⟦X⟧ N]

/-- Modulo a power series submodule `P` into which every element of an
`X`-stable subset `s` is `X`-power torsion, the power series span of `s`
is contained in `P` plus the coefficient span of `s`. -/
theorem restrictScalars_span_le_sup {P : Submodule S⟦X⟧ N} {s : Set N}
    (hX : ∀ y ∈ s, (X : S⟦X⟧) • y ∈ span S s)
    (ht : ∀ y ∈ s, ∃ n : ℕ, (X : S⟦X⟧) ^ n • y ∈ P) :
    (span S⟦X⟧ s).restrictScalars S ≤ P.restrictScalars S ⊔ span S s := by
  have hX' : span S s ≤ (span S s).comap (Algebra.lsmul S S N (X : S⟦X⟧)) :=
    span_le.mpr hX
  intro z hz
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_span_set.mp hz
  refine sum_mem fun y hy ↦ ?_
  have hys : y ∈ s := hc hy
  obtain ⟨n, hyn⟩ := ht y hys
  dsimp only
  rw [eq_shift_mul_X_pow_add_trunc n (c y), add_smul]
  refine add_mem (mem_sup_left ?_) (mem_sup_right ?_)
  · rw [mul_smul]
    exact P.smul_mem _ hyn
  · rw [← Polynomial.eval₂_C_X_eq_coe, ← algebraMap_eq, ← Polynomial.aeval_def]
    exact Polynomial.aeval_apply_smul_mem_of_le_comap' (subset_span hys) _ _ hX'

/-- When `P` is contained in the power series span of `s`, combining `P`
with the coefficient span of `s` recovers the entire power series span. -/
theorem sup_span_eq_restrictScalars_span {P : Submodule S⟦X⟧ N} {s : Set N}
    (hP : P ≤ span S⟦X⟧ s)
    (hX : ∀ y ∈ s, (X : S⟦X⟧) • y ∈ span S s)
    (ht : ∀ y ∈ s, ∃ n : ℕ, (X : S⟦X⟧) ^ n • y ∈ P) :
    P.restrictScalars S ⊔ span S s = (span S⟦X⟧ s).restrictScalars S :=
  le_antisymm (sup_le hP (Submodule.span_le_restrictScalars S S⟦X⟧ s))
    (restrictScalars_span_le_sup hX ht)

end Semiring

section Ring

variable {S N : Type*} [CommRing S] [AddCommGroup N]
    [Module S N] [Module S⟦X⟧ N] [IsScalarTower S S⟦X⟧ N]

/-- An `S`-linear operator that preserves `P` and acts as a scalar `c`
modulo `P` on an `X`-stable subset `s` (whose elements are `X`-power
torsion into `P`) acts as `c` modulo `P` on the power series span of `s`. -/
theorem sub_smul_mem_of_mem_span {T' : Module.End S N} {P : Submodule S⟦X⟧ N} {s : Set N}
    (hX : ∀ y ∈ s, (X : S⟦X⟧) • y ∈ span S s)
    (ht : ∀ y ∈ s, ∃ n : ℕ, (X : S⟦X⟧) ^ n • y ∈ P) {c : S}
    (hc : ∀ y ∈ s, T' y - c • y ∈ P)
    (hP : P.restrictScalars S ≤ (P.restrictScalars S).comap T') :
    ∀ y ∈ span S⟦X⟧ s, T' y - c • y ∈ P := by
  let g : Module.End S N := T' - c • LinearMap.id
  change (span S⟦X⟧ s).restrictScalars S ≤ (P.restrictScalars S).comap g
  exact (restrictScalars_span_le_sup hX ht).trans
    (sup_le (fun y hy ↦ (P.restrictScalars S).sub_mem (hP hy) ((P.restrictScalars S).smul_mem c hy))
      (span_le.mpr hc))

/-- The scalar identity descends to the extended interval. The target
operator need only be linear over the coefficients and preserve the
extended lower submodule. -/
theorem sub_smul_mem_span_image {R M : Type*} [CommSemiring R] [Algebra R S]
    [AddCommMonoid M] [Module R⟦X⟧ M] [Module R⟦X⟧ N] [IsScalarTower R⟦X⟧ S⟦X⟧ N]
    {f : M →ₗ[R⟦X⟧] N} {T' : Module.End S N} {K L : Submodule R⟦X⟧ M}
    (ht : ∀ x ∈ L, ∃ n : ℕ, (X : R⟦X⟧) ^ n • x ∈ K) {c : S}
    (hc : ∀ x ∈ L, T' (f x) - c • f x ∈ span S⟦X⟧ (f '' (K : Set M)))
    (hK : (span S⟦X⟧ (f '' (K : Set M))).restrictScalars S ≤
      ((span S⟦X⟧ (f '' (K : Set M))).restrictScalars S).comap T') :
    ∀ x ∈ span S⟦X⟧ (f '' (L : Set M)), T' x - c • x ∈ span S⟦X⟧ (f '' (K : Set M)) := by
  refine sub_smul_mem_of_mem_span (P := span S⟦X⟧ (f '' (K : Set M)))
    (s := f '' (L : Set M)) ?_ ?_ (by rintro _ ⟨x, hx, rfl⟩; exact hc x hx) hK
  · rintro _ ⟨x, hx, rfl⟩
    rw [← PowerSeries.algebraMap_X (A := R), IsScalarTower.algebraMap_smul, ← map_smul]
    exact subset_span ⟨_, L.smul_mem _ hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hxn⟩ := ht x hx
    refine ⟨n, ?_⟩
    rw [← PowerSeries.algebraMap_X (A := R), ← map_pow,
      IsScalarTower.algebraMap_smul, ← map_smul]
    exact subset_span ⟨_, hxn, rfl⟩

end Ring

end PowerSeries
