/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Lattice.Coefficients
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import QPainleve.RingTheory.LaurentSeries.Localization
import TauCeti.LinearAlgebra.Dimension.BaseChange
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.Filtration
import TauCeti.RingTheory.PowerSeries.Operator
import TauCeti.RingTheory.Spectrum.Prime.Rank.BaseChange

/-! # Scalar actions on intervals of formal lattices after coefficient extension -/

public section

open scoped PowerSeries LaurentSeries
open Submodule TauCeti

namespace TauCeti.ProjectiveLattice

section

variable {R S M N : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    [AddCommMonoid M] [Module R⟦X⟧ M]
    [AddCommGroup N] [Module S N] [Module S⟦X⟧ N] [IsScalarTower S S⟦X⟧ N]
    [Module R⟦X⟧ N] [IsScalarTower R⟦X⟧ S⟦X⟧ N]
    {f : M →ₗ[R⟦X⟧] N} {T' : Module.End S N}

local notation "large(" K ")" => Submodule.restrictScalars S (span S⟦X⟧ (f '' (K : Set M)))

/-- The scalar identity descends to the extended interval. The target
operator need only be linear over the coefficients and preserve the
extended lower submodule. -/
theorem scalar_span {K L : Submodule R⟦X⟧ M}
    (h : K ≤ L) (ht : ∀ x ∈ L, ∃ n : ℕ, (PowerSeries.X : R⟦X⟧) ^ n • x ∈ K) {c : S}
    (hc : ∀ x ∈ L, T' (f x) - c • f x ∈ span S⟦X⟧ (f '' (K : Set M)))
    (hK : large(K) ≤ large(K).comap T') :
    ∀ x ∈ span S⟦X⟧ (f '' (L : Set M)), T' x - c • x ∈ span S⟦X⟧ (f '' (K : Set M)) := by
  let g : Module.End S N := T' - c • LinearMap.id
  change large(L) ≤ large(K).comap g
  rw [← sup_span_image_eq_restrictScalars_span (f := f) h ht]
  refine sup_le (fun x hx ↦ large(K).sub_mem (hK hx) (large(K).smul_mem _ hx))
    (Submodule.span_image_le_iff.mpr hc)

end

section

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra R⸨X⸩ S⸨X⸩] [IsScalarTower R⟦X⟧ R⸨X⸩ S⸨X⸩]
    [AddCommGroup M] [Module R⟦X⟧ M] [Module R⸨X⸩ M]
    [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup N] [Module S N] [Module S⟦X⟧ N] [Module S⸨X⸩ N]
    [IsScalarTower S S⟦X⟧ N] [IsScalarTower S⟦X⟧ S⸨X⸩ N]
    [Module R⟦X⟧ N] [Module R⸨X⸩ N] [IsScalarTower R⟦X⟧ S⟦X⟧ N]
    [IsScalarTower R⸨X⸩ S⸨X⸩ N]
    {f : M →ₗ[R⸨X⸩] N} (hf : IsBaseChange S⸨X⸩ f)
    {T' : Module.End S N}

attribute [local instance] QPainleve.LaurentSeries.isLocalization_map_powers_X
  QPainleve.LaurentSeries.isScalarTower_of_powerSeries_map

local notation "small(" K ")" => Submodule.restrictScalars R (toSubmodule K)
local notation "large(" K ")" => Submodule.restrictScalars S (span S⟦X⟧ (f '' (K : Set M)))

include hf

variable [Module R M] [IsScalarTower R R⟦X⟧ M] {T : Module.End R M}

/-- Extend an ordered scalar flag of lattices without freeness or
flatness assumptions. The two endpoints are transported by taking
power series spans of their images. For a nonempty flag only the
bottom stage needs to be invariant in advance. -/
theorem isScalarFlag_span {r : ℕ} {c : Fin r → R} {d : Fin r → ℕ}
    {Q P : Submodule R M} {K : Fin (r + 1) → ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    (h : IsScalarFlag T c d Q P (fun j ↦ small(K j)))
    (ht : ∀ x, f (T x) = T' (f x))
    (hK : 0 < r → large(K 0) ≤ large(K 0).comap T') :
    IsScalarFlag T' (fun i ↦ algebraMap R S (c i)) d
      ((span S⟦X⟧ (f '' Q)).restrictScalars S) ((span S⟦X⟧ (f '' P)).restrictScalars S)
      (fun j ↦ large(K j)) := by
  have hle : Monotone K := fun _ _ hij _ hx ↦ h.monotone hij hx
  have hm : Monotone (fun j ↦ large(K j)) :=
    fun _ _ hij ↦ span_mono (Set.image_mono (hle hij))
  let := Module.compHom N (algebraMap R S)
  have := IsScalarTower.of_compHom R S N
  have := IsScalarTower.to₁₃₄ R S S⟦X⟧ N
  have := IsScalarTower.to₁₂₄ R R⟦X⟧ S⟦X⟧ N
  have := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ N
  have hb (i : Fin r) := isBaseChange_toSpanSubquotient hf (hle (Fin.castSucc_le_succ i))
  refine ⟨?_, ?_, hm, fun i ↦ ?_, fun i ↦ ?_, fun i x ↦ ?_, fun i ↦ ?_⟩
  · rw [← h.first]
    rfl
  · rw [← h.last]
    rfl
  · have : Module.Finite R ((K i.succ).toSubmodule.Subquotient (K i.castSucc).toSubmodule) :=
      h.finite i
    exact (hb i).finite
  · have : Module.Projective R ((K i.succ).toSubmodule.Subquotient (K i.castSucc).toSubmodule) :=
      h.projective i
    exact Module.Projective.of_equiv (hb i).equiv
  · have : Module.Finite R ((K i.succ).toSubmodule.Subquotient (K i.castSucc).toSubmodule) :=
      h.finite i
    have : Module.Projective R ((K i.succ).toSubmodule.Subquotient (K i.castSucc).toSubmodule) :=
      h.projective i
    exact (Module.rankAtStalk_isBaseChange (hb i) x).trans (h.rank i _)
  · have htor (b : Fin r) : ∀ x ∈ (K b.succ).toSubmodule,
        ∃ n : ℕ, (PowerSeries.X : R⟦X⟧) ^ n • x ∈ (K b.castSucc).toSubmodule := by
      obtain ⟨_, ⟨n, rfl⟩, hLK⟩ :=
        exists_smul_mem (Submonoid.powers (PowerSeries.X : R⟦X⟧)) (K b.succ) (K b.castSucc)
      exact fun x hx ↦ ⟨n, hLK x hx⟩
    have step (b : Fin r) := scalar_span (f := f.restrictScalars R⟦X⟧) (T' := T')
      (c := algebraMap R S (c b)) (hle (Fin.castSucc_le_succ b)) (htor b) (by
        intro x hx
        have he : f (c b • x) = algebraMap R S (c b) • f x :=
          ((f.restrictScalars R⟦X⟧).restrictScalars R).map_smul (c b) x
        rw [LinearMap.restrictScalars_apply, ← ht, ← he, ← map_sub]
        exact subset_span ⟨_, h.scalar b x hx, rfl⟩)
    have stable (j : Fin (r + 1)) : large(K j) ≤ large(K j).comap T' := by
      induction j using Fin.induction with
      | zero => exact hK (Fin.pos i)
      | succ b ih =>
        exact T'.le_comap_of_scalar
          (hm (Fin.castSucc_le_succ b)) (algebraMap R S (c b)) (step b ih)
    exact step i (stable i.castSucc)

end

end TauCeti.ProjectiveLattice
