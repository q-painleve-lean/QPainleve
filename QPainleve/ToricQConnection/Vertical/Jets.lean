/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.EndpointJets
public import QPainleve.ToricQConnection.Vertical.Denominator
import QPainleve.Algebra.Module.Filtration.Orbit.Basic

/-!
# Vertical denominators on endpoint jets

A common power of the chart parameter clears both directions of the shift.
At each negative vertical label the forward factor has root ξ, whereas the
inverse factor at each positive label has root qξ. Both actions preserve the jets of the
same endpoint chart once their poles have been cleared.
-/

public section

open Polynomial Submodule

namespace QPainleve.ToricQConnection

variable {R M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {P : ι → ℤ → Submodule R M} {a b : ι → ℤ} {D Z : Module.End R M}
  {N : ℕ} [Fintype κ] {V : κ → ℤ → Submodule R M} {ε : κ → ℤ} {q : Rˣ} {ξ : κ → R}
  {F : M ≃ₗ[R] M}

/-- The two vertical denominators, followed by the same chart power, preserve
every jet kernel. Each direction counts only the poles needed on that side.
At an increasing endpoint a polynomial factor costs no extra chart powers. -/
theorem clear_vertical_jets (ha : ∀ i, Antitone (P i))
    (hf : ∀ i s x, F x ∈ P i (s + a i) ↔ x ∈ P i s)
    (hd : ∀ i s, (P i s).map D ≤ P i (s + b i))
    (hz : ∀ i s, (P i s).map Z ≤ P i (s + |b i|))
    (hu : (⨅ j, V j 0).map Z ≤ ⨅ j, V j 0)
    (hv : ∀ j, Antitone (V j)) (he : ∀ j, ε j = 1 ∨ ε j = -1)
    (hF : ∀ j k x, F x ∈ V j (k + ε j) ↔ x ∈ V j k)
    (hc : ∀ j (k : ℤ), ∀ x ∈ V j k,
      D x - ((↑(q ^ ((1 - ε j) / 2 - ε j * k)) : R) * ξ j) • x ∈ V j (k + 1))
    (hn : ∀ i, 0 ≤ a i + N * |b i| +
      min 0 ((↑(Finset.univ.filter fun j ↦ ε j = -1).card : ℤ) * b i))
    (hn' : ∀ i, 0 ≤ -a i + N * |b i| +
      min 0 ((↑(Finset.univ.filter fun j ↦ ε j = 1).card : ℤ) * b i)) :
    let J := jetStep (⨅ j, V j 0) P b
    (∀ n, J n ≤ (J n).comap (Z ^ N * aeval D (∏ j with ε j = -1,
      (X - C (ξ j))) * F.toLinearMap)) ∧
    (∀ n, J n ≤ (J n).comap (Z ^ N * aeval D (∏ j with ε j = 1,
      (X - C ((q : R) * ξ j))) * F.symm.toLinearMap)) := by
  constructor
  · refine clear_split_jetStep (a := a) ha
      (fun i s ↦ map_le_iff_le_comap.mpr fun {x} hx ↦ (hf i s x).mpr hx) hd hz hu
      _ ξ (fun x hx ↦ ?_) hn
    simpa using clear_forward hv he hF hc 1 hx
  · refine clear_split_jetStep (a := -a) ha
      (fun i s ↦ (LinearEquiv.map_symm_of_mem_step_iff (hf i) s).le) hd hz hu _
      (fun j ↦ (q : R) * ξ j) (fun x hx ↦ ?_) hn'
    simpa using clear_backward hv he hF hc 1 hx

end QPainleve.ToricQConnection
