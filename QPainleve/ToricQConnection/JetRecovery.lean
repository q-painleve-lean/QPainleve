/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.EndpointJets
public import QPainleve.Algebra.Module.Filtration.Orbit.Denominator

/-!
# Recovering an action on the vertical module from one endpoint

Two actions intertwining the chart parameter with the same injection agree
if their cleared jet maps agree and every section can reach the chart.
The split denominator can have repeated unit roots.
-/

public section

open Polynomial Submodule

namespace QPainleve.ToricQConnection

variable {R M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {P : ι → ℤ → Submodule R M} {a b : ι → ℤ} {D Z : Module.End R M}
  {H : Submodule R M} {N : ℕ}

/-- For either direction of a rational shift, test equality on H
using only its denominator, a pole bound, and the induced jet maps. Only the
filtration used for cancellation needs to exhaust the ambient module.
The denominator need not be minimal. -/
theorem eqOn_iff_split_jets (ha : ∀ i, Antitone (P i))
    (haccess : ∀ x ∈ H, ∃ k : ℕ, (Z ^ k) x ∈ jetStep H P b 0)
    {j : ι} (hexj : ⨆ s, P j s = ⊤)
    (hs : ⨅ s, P j s = ⊥) (hb : b j ≠ 0)
    (hd : ∀ i s, (P i s).map D ≤ P i (s + b i))
    (hj : b j < 0 → ∀ s x, D x ∈ P j (s + b j) → x ∈ P j s)
    (hz : ∀ i s, (P i s).map Z ≤ P i (s + |b i|)) (hu : H.map Z ≤ H)
    (hi : Function.Injective (Z ^ N)) {T : M → M} (ht : Function.Injective T)
    {F G : Module.End R M} (hF : Function.Semiconj F Z T) (hG : Function.Semiconj G Z T)
    (hf : ∀ i s, (P i s).map F ≤ P i (s + a i))
    (hg : ∀ i s, (P i s).map G ≤ P i (s + a i))
    (t : Finset κ) (u : κ → Rˣ)
    (hf' : ∀ x ∈ H, aeval D (∏ l ∈ t, (X - C (u l : R))) (F x) ∈ H)
    (hg' : ∀ x ∈ H, aeval D (∏ l ∈ t, (X - C (u l : R))) (G x) ∈ H)
    (hn : ∀ i, 0 ≤ a i + N * |b i| + min 0 ((t.card : ℤ) * b i)) :
    let A := Z ^ N * aeval D (∏ l ∈ t, (X - C (u l : R)))
    let h₁ := clear_split_jetStep ha hf hd hz hu t (fun l ↦ ↑(u l)) hf' hn
    let h₂ := clear_split_jetStep ha hg hd hz hu t (fun l ↦ ↑(u l)) hg' hn
    Set.EqOn F G H ↔ ∀ n, Subquotient.map (A * F) (h₁ 0) (h₁ n) =
      Subquotient.map (A * G) (h₂ 0) (h₂ n) := by
  refine eqOn_iff_cleared_jets (ha j) hs hb haccess ?_ ht hF hG _ _
  exact hi.comp (Module.End.injective_aeval_prod_X_sub_C_of_shift
    (fun _ s _ hx ↦ hd j s (mem_map_of_mem hx)) hj (ha j) hexj hs hb t u)

end QPainleve.ToricQConnection
