/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Criterion
public import QPainleve.RingTheory.Grassmannian.ScalarSteps.BaseChange
import TauCeti.RingTheory.Spectrum.Prime.RingHom

/-! # The open locus of the subbundle exchange criterion -/

public section

open LinearMap
open scoped Module.Grassmannian

namespace Module.Grassmannian.HasScalarSteps

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r s : ℕ}
    {P : G(s, M; R)} {T : End R M} {a b : R} (hp : P.HasScalarSteps T a b)
    [Module.Finite R M] [Projective R M] (hd : ∀ p, rankAtStalk (R := R) M p = s + r)

include hp hd

/-- An arbitrary test algebra admits subbundle exchange exactly when its
spectrum lands in the open cut out by the shifted minors. -/
theorem canExchange_baseChange_iff (S : Type*) [CommRing S] [Algebra R S] :
    CanExchange (T.baseChange S) (algebraMap R S a) (algebraMap R S b) r s ↔
      ∀ p : PrimeSpectrum S, p.comap (algebraMap R S) ∉ PrimeSpectrum.zeroLocus
        ((range (T - a • 1)).minorsIdeal (min r s) : Set R) := by
  rw [(hp.baseChange S).canExchange_iff_minorsIdeal_eq_top
    (fun p ↦ (rankAtStalk_baseChange p).trans (hd _)), algebraMap_smul,
    ← LinearMap.baseChange_one, ← LinearMap.baseChange_smul, ← LinearMap.baseChange_sub,
    range_baseChange, Submodule.minorsIdeal_baseChange,
    Ideal.map_eq_top_iff_forall_comap_notMem_zeroLocus]

/-- It suffices to test on any family whose images contain all closed
points of the base. No flatness assumption is needed. -/
theorem canExchange_iff_forall_baseChange {ι : Type*}
    (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    (hc : ∀ (m : Ideal R) [m.IsMaximal], ∃ i, ∃ p : PrimeSpectrum (S i),
      (p.comap (algebraMap R (S i))).asIdeal = m) :
    CanExchange T a b r s ↔ ∀ i, CanExchange (T.baseChange (S i))
      (algebraMap R (S i) a) (algebraMap R (S i) b) r s := by
  refine ⟨fun h i ↦ h.baseChange _, fun h ↦ ?_⟩
  rw [hp.canExchange_iff_minorsIdeal_eq_top hd]
  by_contra hn
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨i, p, rfl⟩ := hc m
  exact (hp.canExchange_baseChange_iff hd (S i)).mp (h i) p hle

end Module.Grassmannian.HasScalarSteps
