/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Shift
public import QPainleve.LinearAlgebra.Quotient.Separated
public import QPainleve.Algebra.Module.Filtration.Intersection.Basic
import Mathlib.Data.Fintype.Order
import TauCeti.Algebra.Polynomial.Degree.Operations

/-!
# Clearing a rational action on endpoint jets

On one chart, H encodes all vertical conditions and P ranges over the
labels at this end. A denominator p clears the vertical conditions.
An extra power of the chart parameter Z then preserves every jet kernel.
-/

public noncomputable section

open Polynomial Submodule

namespace QPainleve.ToricQConnection

section

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The order-n jet kernel in a chart, including the vertical conditions. -/
def jetStep (H : Submodule R M) (P : ι → ℤ → Submodule R M) (b : ι → ℤ) (n : ℕ) :=
  H ⊓ intersectionStep P (fun i ↦ n * |b i|)

variable {H : Submodule R M} {P : ι → ℤ → Submodule R M} {b : ι → ℤ}

theorem jetStep_def (n : ℕ) :
    jetStep H P b n = H ⊓ intersectionStep P (fun i ↦ n * |b i|) := by rfl

@[simp] theorem mem_jetStep {n : ℕ} {x : M} :
    x ∈ jetStep H P b n ↔ x ∈ H ∧ ∀ i, x ∈ P i (n * |b i|) := by
  rw [jetStep, mem_inf, mem_intersectionStep]

@[simp] theorem jetStep_zero (H : Submodule R M) (P : ι → ℤ → Submodule R M) (b : ι → ℤ) :
    jetStep H P b 0 = H ⊓ intersectionStep P 0 := by simp [jetStep, Pi.zero_def]

/-- Higher jet precision imposes stronger bounds. -/
theorem antitone_jetStep (H : Submodule R M) (b : ι → ℤ) (ha : ∀ i, Antitone (P i)) :
    Antitone (jetStep H P b) := by
  intro n m h
  exact inf_le_inf_left _ (antitone_intersectionStep P ha fun i ↦
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (abs_nonneg _))

/-- A single separated endpoint of nonzero weight suffices to detect all sections. -/
theorem iInf_jetStep_eq_bot (H : Submodule R M) {j : ι} (ha : Antitone (P j))
    (hs : ⨅ s, P j s = ⊥) (hb : b j ≠ 0) : ⨅ n, jetStep H P b n = ⊥ := by
  refine eq_bot_iff.mpr ?_
  simp only [jetStep_def]
  rw [← hs]
  refine iInf_mono' fun s ↦ ⟨s.toNat, inf_le_right.trans ((intersectionStep_le P j).trans (ha ?_))⟩
  exact (Int.self_le_toNat s).trans (le_mul_of_one_le_right (Int.natCast_nonneg _)
    (Int.one_le_abs hb))

/-- A common power works for any finite set of nonvertical labels.
The degree bound can be taken to be the number of linear factors. -/
theorem exists_jet_clearing_bound [Finite ι] (a b : ι → ℤ) (hb : ∀ i, b i ≠ 0) (d : ℕ) :
    ∃ N : ℕ, ∀ i, |a i| ≤ ((N : ℤ) - d) * |b i| := by
  obtain ⟨k, hk⟩ := Finite.exists_le fun i ↦ (a i).natAbs
  refine ⟨k + d, fun i ↦ ?_⟩
  rw [Nat.cast_add, add_sub_cancel_right]
  exact (show |a i| ≤ (k : ℤ) by simpa using Int.ofNat_le.mpr (hk i)).trans
    (le_mul_of_one_le_right (Int.natCast_nonneg _) (Int.one_le_abs (hb i)))

variable {Z : Module.End R M}

/-- A common power moves a section into the specified jet kernel, even when
the shifts of the different endpoint filtrations have different sizes. -/
theorem exists_pow_mem_jetStep [Finite ι] (ha : ∀ i, Antitone (P i)) (hex : ∀ i, H ≤ ⨆ s, P i s)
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

end

section

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {H : Submodule R M} {P : ι → ℤ → Submodule R M} {b : ι → ℤ} {Z : Module.End R M}

/-- For a fixed injective clearing operator, agreement of the induced maps
on all jets recovers the original action on the chart. -/
theorem eqOn_of_cleared_jets {j : ι} (ha : Antitone (P j)) (hs : ⨅ s, P j s = ⊥)
    (hb : b j ≠ 0) {C F G : Module.End R M} (hi : Function.Injective C)
    (hf : ∀ n, jetStep H P b n ≤ (jetStep H P b n).comap (C * F))
    (hg : ∀ n, jetStep H P b n ≤ (jetStep H P b n).comap (C * G))
    (he : ∀ n, Subquotient.map (C * F) (hf 0) (hf n) =
      Subquotient.map (C * G) (hg 0) (hg n)) :
    Set.EqOn F G (jetStep H P b 0) := by
  intro x hx
  apply hi
  exact Subquotient.eqOn_of_map_eq (hf 0) (hg 0) hf hg
    (by rw [iInf_jetStep_eq_bot H ha hs hb]; exact disjoint_bot_right) he hx

/-- Equality on H can be tested after clearing poles and passing to all jets
of a single chart. Only one endpoint needs to be separated. The target shift
T may for instance be a unit multiple of Z. -/
theorem eqOn_iff_cleared_jets {j : ι} (ha : Antitone (P j))
    (hs : ⨅ s, P j s = ⊥) (hb : b j ≠ 0)
    (haccess : ∀ x ∈ H, ∃ k : ℕ, (Z ^ k) x ∈ jetStep H P b 0)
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
    obtain ⟨k, hk⟩ := haccess x hx
    have h := eqOn_of_cleared_jets ha hs hb hi hf hg he hk
    rw [pow_apply_eq_iterate, hF.iterate_right k x, hG.iterate_right k x] at h
    exact ht.iterate k h

end

variable {ι : Type*}

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {H : Submodule R M} {P : ι → ℤ → Submodule R M}
  {D Z F : Module.End R M} {a : ι → ℤ} {p : R[X]} {N : ℕ}

/-- Polynomial powers incur a loss only at a negatively shifted endpoint.
At a positive endpoint only the initial shift needs to be cleared. -/
theorem clear_jetStep_of_signed_bound (ha : ∀ i, Antitone (P i))
    (hf : ∀ i s, (P i s).map F ≤ P i (s + a i))
    (hx : ∀ i s, (P i s).map D ≤ P i (s + b i))
    (hz : ∀ i s, (P i s).map Z ≤ P i (s + |b i|))
    (hh : H.map (aeval D p * F) ≤ H) (hu : H.map Z ≤ H)
    (hn : ∀ i, 0 ≤ a i + N * |b i| + min 0 ((p.natDegree : ℤ) * b i)) (n : ℕ) :
    jetStep H P b n ≤ (jetStep H P b n).comap (Z ^ N * aeval D p * F) := by
  intro x h
  obtain ⟨h₀, h₁⟩ := mem_jetStep.mp h
  rw [mem_comap, mem_jetStep]
  constructor
  · have he := hh (mem_map_of_mem h₀)
    exact H.le_comap_pow_of_le_comap (map_le_iff_le_comap.mp hu) N he
  · intro i
    have hni := hn i
    exact Module.End.pow_aeval_apply_mem (ha i) (hf i) (hx i) (hz i) p N
      (by omega) (by omega) (h₁ i)

/-- The uniform estimate from `exists_jet_clearing_bound` suffices at both ends. -/
theorem clear_jetStep {X : Module.End R M} (ha : ∀ i, Antitone (P i))
    (hf : ∀ i s, (P i s).map F ≤ P i (s + a i))
    (hx : ∀ i s, (P i s).map X ≤ P i (s + b i))
    (hz : ∀ i s, (P i s).map Z ≤ P i (s + |b i|))
    (hh : H.map (aeval X p * F) ≤ H) (hu : H.map Z ≤ H)
    (hn : ∀ i, |a i| ≤ ((N : ℤ) - p.natDegree) * |b i|) (n : ℕ) :
    jetStep H P b n ≤ (jetStep H P b n).comap (Z ^ N * aeval X p * F) := by
  apply clear_jetStep_of_signed_bound ha hf hx hz hh hu _ n
  intro i
  have hi := hn i
  rw [sub_mul] at hi
  have := mul_nonneg (Int.natCast_nonneg p.natDegree) (abs_nonneg (b i))
  have hl := mul_le_mul_of_nonneg_left (neg_le_abs (b i)) (Int.natCast_nonneg p.natDegree)
  rw [mul_neg] at hl
  have := neg_le_abs (a i)
  omega

end

section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {H : Submodule R M} {P : ι → ℤ → Submodule R M}
  {D Z : Module.End R M} {a : ι → ℤ} {N : ℕ} {κ : Type*}

/-- The number of linear factors bounds the extra loss at either endpoint,
including repeated roots and the empty product. -/
theorem clear_split_jetStep {F : Module.End R M}
    (ha : ∀ i, Antitone (P i)) (hf : ∀ i s, (P i s).map F ≤ P i (s + a i))
    (hd : ∀ i s, (P i s).map D ≤ P i (s + b i))
    (hz : ∀ i s, (P i s).map Z ≤ P i (s + |b i|)) (hu : H.map Z ≤ H)
    (t : Finset κ) (u : κ → R)
    (hh : ∀ x ∈ H, aeval D (∏ j ∈ t, (X - C (u j))) (F x) ∈ H)
    (hn : ∀ i, 0 ≤ a i + N * |b i| + min 0 ((t.card : ℤ) * b i)) (n : ℕ) :
    jetStep H P b n ≤ (jetStep H P b n).comap
      (Z ^ N * aeval D (∏ j ∈ t, (X - C (u j))) * F) := by
  refine clear_jetStep_of_signed_bound ha hf hd hz
    (map_le_iff_le_comap.mpr fun {x} hx ↦ hh x hx) hu ?_ n
  have hdg : (∏ j ∈ t, (X - C (u j))).natDegree ≤ t.card := by
    simpa only [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def,
      Multiset.card_map, Finset.card_def] using
      Polynomial.natDegree_multiset_prod_X_sub_C_le (t.val.map u)
  intro i
  have := hn i
  rcases le_total (b i) 0 with hi | hi
  · have := mul_le_mul_of_nonpos_right (Int.ofNat_le.mpr hdg) hi
    omega
  · have := mul_nonneg (Int.natCast_nonneg (∏ j ∈ t, (X - C (u j))).natDegree) hi
    omega

end

end QPainleve.ToricQConnection
