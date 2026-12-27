/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.JetRecovery
public import QPainleve.ToricQConnection.VerticalDenominator
public import QPainleve.Algebra.Module.Filtration.Orbit.Denominator
import TauCeti.Algebra.Polynomial.Degree.Operations

/-!
# Vertical denominators on endpoint jets

A common power of the chart parameter clears both directions of the shift.
At each negative vertical label the forward factor has root ξ, whereas the
inverse factor at each positive label has root qξ. The resulting comparison
uses one endpoint chart and detects the original actions on all of H.
-/

public section

open Polynomial Submodule

namespace QPainleve.ToricQConnection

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

/-- For either direction of a rational shift, test equality on the whole
vertical module using only its denominator, a pole bound, and the induced
jet maps. The denominator need not be minimal. -/
theorem eqOn_iff_split_jets [Finite ι] (ha : ∀ i, Antitone (P i))
    (hex : ∀ i, ⨆ s, P i s = ⊤) {j : ι} (hs : ⨅ s, P j s = ⊥) (hb : ∀ i, b i ≠ 0)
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
    (fun s x ↦ ⟨hj s x, fun hx ↦ hd j s (mem_map_of_mem hx)⟩) (ha j) (hex j) hs (hb j) t u)

variable [Fintype κ] {V : κ → ℤ → Submodule R M} {ε : κ → ℤ} {q : Rˣ} {ξ : κ → R}
  {F : M ≃ₗ[R] M}

/-- The two vertical denominators, followed by the same chart power, preserve
every jet kernel. It suffices to count the larger of the two sets of poles.
In particular the total number of vertical labels always suffices. -/
theorem clear_vertical_jets (ha : ∀ i, Antitone (P i))
    (hf : ∀ i s x, F x ∈ P i (s + a i) ↔ x ∈ P i s)
    (hd : ∀ i s, (P i s).map D ≤ P i (s + b i))
    (hz : ∀ i s, (P i s).map Z ≤ P i (s + |b i|))
    (hu : (⨅ j, V j 0).map Z ≤ ⨅ j, V j 0)
    (hv : ∀ j, Antitone (V j)) (he : ∀ j, ε j = 1 ∨ ε j = -1)
    (hF : ∀ j k x, F x ∈ V j (k + ε j) ↔ x ∈ V j k)
    (hc : ∀ j (k : ℤ), ∀ x ∈ V j k,
      D x - ((↑(q ^ ((1 - ε j) / 2 - ε j * k)) : R) * ξ j) • x ∈ V j (k + 1))
    (hn : ∀ i, |a i| ≤ ((N : ℤ) - max (Finset.univ.filter fun j ↦ ε j = -1).card
      (Finset.univ.filter fun j ↦ ε j = 1).card) * |b i|) :
    let J := jetStep (⨅ j, V j 0) P b
    (∀ n, J n ≤ (J n).comap (Z ^ N * aeval D (∏ j with ε j = -1,
      (X - C (ξ j))) * F.toLinearMap)) ∧
    (∀ n, J n ≤ (J n).comap (Z ^ N * aeval D (∏ j with ε j = 1,
      (X - C ((q : R) * ξ j))) * F.symm.toLinearMap)) := by
  constructor
  · refine clear_split_jetStep (a := a) ha
      (fun i s ↦ map_le_iff_le_comap.mpr fun {x} hx ↦ (hf i s x).mpr hx) hd hz hu
      _ ξ (fun x hx ↦ ?_) (fun i ↦ ?_)
    · simpa using clear_forward hv he hF hc 1 hx
    · exact (hn i).trans (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (by exact_mod_cast le_max_left _ _) _) (abs_nonneg _))
  · refine clear_split_jetStep (a := -a) ha ?_ hd hz hu _ (fun j ↦ (q : R) * ξ j)
      (fun x hx ↦ ?_) (fun i ↦ ?_)
    · intro i s
      apply map_le_iff_le_comap.mpr
      intro x hx
      change F.symm x ∈ P i (s + -a i)
      rwa [← hf, F.apply_symm_apply, neg_add_cancel_right]
    · simpa using clear_backward hv he hF hc 1 hx
    · rw [Pi.neg_apply, abs_neg]
      exact (hn i).trans (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (by exact_mod_cast le_max_right _ _) _) (abs_nonneg _))

end QPainleve.ToricQConnection
