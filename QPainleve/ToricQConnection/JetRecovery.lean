/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.EndpointJets
public import QPainleve.Algebra.Module.Filtration.Orbit.Denominator
import TauCeti.Algebra.Polynomial.Degree.Operations

/-!
# Recovering an action on the vertical module from one endpoint

Every section satisfying the vertical conditions can be moved into the chart
by a power of its parameter. Two actions intertwining this parameter with the
same injection are therefore determined on the entire vertical module by
their cleared jet maps. Split denominators account for repeated roots through
their multiplicities.
-/

public section

open Polynomial Submodule

namespace QPainleve.ToricQConnection

section

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] [Finite ι]
  {H : Submodule R M} {P : ι → ℤ → Submodule R M} {b : ι → ℤ} {Z : Module.End R M}

/-- A common power moves a section into the specified jet kernel, even when
the shifts of the different endpoint filtrations have different sizes. -/
theorem exists_pow_mem_jetStep (ha : ∀ i, Antitone (P i)) (hex : ∀ i, H ≤ ⨆ s, P i s)
    (hb : ∀ i, b i ≠ 0) (hz : ∀ i s, (P i s).map Z ≤ P i (s + |b i|))
    (hu : H.map Z ≤ H) (n : ℕ) {x : M} (hx : x ∈ H) :
    ∃ k : ℕ, (Z ^ k) x ∈ jetStep H P b n := by
  obtain ⟨s, hs⟩ := exists_mem_intersectionStep_of_mem_iSup ha (fun i ↦ hex i hx)
  obtain ⟨k, hk⟩ := exists_jet_clearing_bound s b hb n
  refine ⟨k, mem_jetStep.mpr ⟨H.le_comap_pow_of_le_comap (map_le_iff_le_comap.mp hu) k hx,
    fun i ↦ ha i ?_ (Module.End.pow_mem_shift (hz i) ((mem_intersectionStep P).mp hs i) k)⟩⟩
  have h := (neg_le_abs (s i)).trans (hk i)
  rw [sub_mul] at h
  omega

/-- Equality on H can be tested after clearing poles and passing to all jets
of a single chart. Only one endpoint needs to be separated. The target shift
T may for instance be a unit multiple of Z. -/
theorem eqOn_iff_cleared_jets (ha : ∀ i, Antitone (P i)) (hex : ∀ i, H ≤ ⨆ s, P i s)
    {j : ι} (hs : ⨅ s, P j s = ⊥) (hb : ∀ i, b i ≠ 0)
    (hz : ∀ i s, (P i s).map Z ≤ P i (s + |b i|)) (hu : H.map Z ≤ H)
    {C F G : Module.End R M} {T : M → M} (hi : Function.Injective C)
    (ht : Function.Injective T) (hF : Function.Semiconj F Z T) (hG : Function.Semiconj G Z T)
    (hf : ∀ n, jetStep H P b n ≤ (jetStep H P b n).comap (C * F))
    (hg : ∀ n, jetStep H P b n ≤ (jetStep H P b n).comap (C * G)) :
    Set.EqOn F G H ↔ ∀ n, Subquotient.map (C * F) (hf 0) (hf n) =
      Subquotient.map (C * G) (hg 0) (hg n) := by
  constructor
  · intro he n
    apply Submodule.quot_hom_ext
    intro x
    rw [Subquotient.map_mk, Subquotient.map_mk]
    congr 1
    exact Subtype.ext (congrArg C (he (mem_jetStep.mp x.property).1))
  · intro he x hx
    obtain ⟨k, hk⟩ := exists_pow_mem_jetStep ha hex hb hz hu 0 hx
    have h := eqOn_of_cleared_jets (ha j) hs (hb j) hi hf hg he hk
    rw [pow_apply_eq_iterate, hF.iterate_right k x, hG.iterate_right k x] at h
    exact ht.iterate k h

end

variable {R M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {P : ι → ℤ → Submodule R M} {a b : ι → ℤ} {D Z : Module.End R M}
  {H : Submodule R M} {N : ℕ}

/-- The number of linear factors bounds the extra loss at either endpoint,
including repeated roots and the empty product. -/
theorem clear_split_jetStep {F : Module.End R M}
    (ha : ∀ i, Antitone (P i)) (hf : ∀ i s, (P i s).map F ≤ P i (s + a i))
    (hd : ∀ i s, (P i s).map D ≤ P i (s + b i))
    (hz : ∀ i s, (P i s).map Z ≤ P i (s + |b i|)) (hu : H.map Z ≤ H)
    (t : Finset κ) (u : κ → R)
    (hh : ∀ x ∈ H, aeval D (∏ j ∈ t, (X - C (u j))) (F x) ∈ H)
    (hn : ∀ i, |a i| ≤ ((N : ℤ) - t.card) * |b i|) (n : ℕ) :
    jetStep H P b n ≤ (jetStep H P b n).comap
      (Z ^ N * aeval D (∏ j ∈ t, (X - C (u j))) * F) := by
  refine clear_jetStep ha hf hd hz (map_le_iff_le_comap.mpr fun {x} hx ↦ hh x hx) hu
    (fun i ↦ (hn i).trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (abs_nonneg _))) n
  apply Int.ofNat_le.mpr
  rw [Finset.prod, ← (X - C ·).comp_def u, ← Multiset.map_map]
  simpa using natDegree_multiset_prod_X_sub_C_le (t.val.map u)

/-- For either direction of a rational shift, test equality on H
using only its denominator, a pole bound, and the induced jet maps. Only the
filtration used for cancellation needs to exhaust the ambient module.
The denominator need not be minimal. -/
theorem eqOn_iff_split_jets [Finite ι] (ha : ∀ i, Antitone (P i))
    (hex : ∀ i, H ≤ ⨆ s, P i s) {j : ι} (hexj : ⨆ s, P j s = ⊤)
    (hs : ⨅ s, P j s = ⊥) (hb : ∀ i, b i ≠ 0)
    (hd : ∀ i s, (P i s).map D ≤ P i (s + b i))
    (hj : ∀ s x, D x ∈ P j (s + b j) → x ∈ P j s)
    (hz : ∀ i s, (P i s).map Z ≤ P i (s + |b i|)) (hu : H.map Z ≤ H)
    (hi : Function.Injective (Z ^ N)) {T : M → M} (ht : Function.Injective T)
    {F G : Module.End R M} (hF : Function.Semiconj F Z T) (hG : Function.Semiconj G Z T)
    (hf : ∀ i s, (P i s).map F ≤ P i (s + a i))
    (hg : ∀ i s, (P i s).map G ≤ P i (s + a i))
    (t : Finset κ) (u : κ → Rˣ)
    (hf' : ∀ x ∈ H, aeval D (∏ l ∈ t, (X - C (u l : R))) (F x) ∈ H)
    (hg' : ∀ x ∈ H, aeval D (∏ l ∈ t, (X - C (u l : R))) (G x) ∈ H)
    (hn : ∀ i, |a i| ≤ ((N : ℤ) - t.card) * |b i|) :
    let A := Z ^ N * aeval D (∏ l ∈ t, (X - C (u l : R)))
    let h₁ := clear_split_jetStep ha hf hd hz hu t (fun l ↦ ↑(u l)) hf' hn
    let h₂ := clear_split_jetStep ha hg hd hz hu t (fun l ↦ ↑(u l)) hg' hn
    Set.EqOn F G H ↔ ∀ n, Subquotient.map (A * F) (h₁ 0) (h₁ n) =
      Subquotient.map (A * G) (h₂ 0) (h₂ n) := by
  refine eqOn_iff_cleared_jets ha hex hs hb hz hu ?_ ht hF hG _ _
  exact hi.comp (Module.End.injective_aeval_prod_X_sub_C_of_shift
    (fun s x ↦ ⟨hj s x, fun hx ↦ hd j s (mem_map_of_mem hx)⟩) (ha j) hexj hs (hb j) t u)

end QPainleve.ToricQConnection
