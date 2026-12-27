/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.PolynomialShift
public import QPainleve.LinearAlgebra.Quotient.Separated
import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
import Mathlib.Data.Fintype.Order
public import QPainleve.Algebra.Module.Filtration.Intersection

/-!
# Clearing a rational action on endpoint jets

On one chart, H encodes all vertical conditions and P ranges over the
labels at this end. A denominator p clears the vertical conditions.
An extra power of the chart parameter Z then preserves every jet kernel.
-/

public noncomputable section

open Polynomial Submodule

namespace QPainleve.ToricQConnection

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]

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
  apply le_iInf
  intro s
  refine (iInf_le _ s.toNat).trans (inf_le_right.trans
    ((intersectionStep_le P j).trans (ha ?_)))
  exact (Int.self_le_toNat s).trans (le_mul_of_one_le_right (Int.natCast_nonneg _)
    (Int.one_le_abs hb))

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

/-- A common power works for any finite set of nonvertical labels.
The degree bound can be taken to be the number of linear factors. -/
theorem exists_jet_clearing_bound [Finite ι] (a b : ι → ℤ) (hb : ∀ i, b i ≠ 0) (d : ℕ) :
    ∃ N : ℕ, ∀ i, |a i| ≤ ((N : ℤ) - d) * |b i| := by
  obtain ⟨k, hk⟩ := Finite.exists_le fun i ↦ (a i).natAbs
  refine ⟨k + d, fun i ↦ ?_⟩
  rw [Nat.cast_add, add_sub_cancel_right]
  exact (show |a i| ≤ (k : ℤ) by simpa using Int.ofNat_le.mpr (hk i)).trans
    (le_mul_of_one_le_right (Int.natCast_nonneg _) (Int.one_le_abs (hb i)))

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {H : Submodule R M} {P : ι → ℤ → Submodule R M}
  {X Z F : Module.End R M} {a : ι → ℤ} {p : R[X]} {N : ℕ}

/-- The degree of the denominator bounds the maximum pole loss at infinity.
The same estimate applies at zero and to either direction of the action. -/
theorem clear_jetStep (ha : ∀ i, Antitone (P i))
    (hf : ∀ i s, (P i s).map F ≤ P i (s + a i))
    (hx : ∀ i s, (P i s).map X ≤ P i (s + b i))
    (hz : ∀ i s, (P i s).map Z ≤ P i (s + |b i|))
    (hh : H.map (aeval X p * F) ≤ H) (hu : H.map Z ≤ H)
    (hn : ∀ i, |a i| ≤ ((N : ℤ) - p.natDegree) * |b i|) (n : ℕ) :
    jetStep H P b n ≤ (jetStep H P b n).comap (Z ^ N * aeval X p * F) := by
  intro x h
  obtain ⟨h₀, h₁⟩ := mem_jetStep.mp h
  rw [mem_comap, mem_jetStep]
  constructor
  · have he := hh (mem_map_of_mem h₀)
    exact Module.End.pow_apply_mem_of_map_le (F := fun _ ↦ H) (fun _ ↦ hu) (m := 0) he N
  · intro i
    have hni := hn i
    rw [sub_mul] at hni
    have he := neg_le_abs (a i)
    have hpos := mul_nonneg (Int.natCast_nonneg p.natDegree) (abs_nonneg (b i))
    have hlo := mul_le_mul_of_nonneg_left (neg_le_abs (b i)) (Int.natCast_nonneg p.natDegree)
    rw [mul_neg] at hlo
    exact Module.End.pow_aeval_apply_mem (ha i) (hf i) (hx i) (hz i) p N
      (by omega) (by omega) (h₁ i)

end QPainleve.ToricQConnection
