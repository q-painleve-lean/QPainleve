/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.EndpointJets

/-!
# Recovering an action on the vertical module from one endpoint

Every section satisfying the vertical conditions can be moved into the chart
by a power of its parameter. Two actions intertwining this parameter with the
same injection are therefore determined on the entire vertical module by
their cleared jet maps.
-/

public section

open Submodule

namespace QPainleve.ToricQConnection

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] [Finite ι]
  {H : Submodule R M} {P : ι → ℤ → Submodule R M} {b : ι → ℤ} {Z : Module.End R M}

/-- A common power moves a section into the specified jet kernel, even when
the shifts of the different endpoint filtrations have different sizes. -/
theorem exists_pow_mem_jetStep (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ s, P i s = ⊤)
    (hb : ∀ i, b i ≠ 0) (hz : ∀ i s, (P i s).map Z ≤ P i (s + |b i|))
    (hu : H.map Z ≤ H) (n : ℕ) {x : M} (hx : x ∈ H) :
    ∃ k : ℕ, (Z ^ k) x ∈ jetStep H P b n := by
  obtain ⟨s, hs⟩ := exists_mem_intersectionStep_of_iSup_eq_top ha hex x
  obtain ⟨k, hk⟩ := exists_jet_clearing_bound s b hb n
  refine ⟨k, mem_jetStep.mpr ⟨H.le_comap_pow_of_le_comap (map_le_iff_le_comap.mp hu) k hx,
    fun i ↦ ha i ?_ (Module.End.pow_mem_shift (hz i) ((mem_intersectionStep P).mp hs i) k)⟩⟩
  have h := (neg_le_abs (s i)).trans (hk i)
  rw [sub_mul] at h
  omega

/-- Equality on H can be tested after clearing poles and passing to all jets
of a single chart. Only one endpoint needs to be separated. The target shift
T may for instance be a unit multiple of Z. -/
theorem eqOn_iff_cleared_jets (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ s, P i s = ⊤)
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
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Subquotient.map_mk, Subquotient.map_mk]
    congr 1
    exact Subtype.ext (congrArg C (he (mem_jetStep.mp x.property).1))
  · intro he x hx
    obtain ⟨k, hk⟩ := exists_pow_mem_jetStep ha hex hb hz hu 0 hx
    have h := eqOn_of_cleared_jets (ha j) hs (hb j) hi hf hg he hk
    rw [pow_apply_eq_iterate, hF.iterate_right k x, hG.iterate_right k x] at h
    exact ht.iterate k h

end QPainleve.ToricQConnection
