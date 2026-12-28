/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Subquotient.Rank
public import QPainleve.LinearAlgebra.Submodule.Semilinear

/-! # Invariant subspaces of a single semilinear cyclic factor -/

public section

open scoped PowerSeries Pointwise
open Module Submodule

namespace QPainleve.ToricQConnection.HasCyclicStep

variable {K D M : Type*} [Field K] [Field D] [AddCommGroup M]
    [Algebra K⟦X⟧ D] [IsFractionRing K⟦X⟧ D] [Algebra K D]
    [Module K M] [Module K⟦X⟧ M] [Module D M]
    [IsScalarTower K K⟦X⟧ M] [IsScalarTower K D M] [IsScalarTower K⟦X⟧ D M]
    {z F p : M ≃ₗ[K] M} {m : ℕ} {a u v : ℤ} {L : Submodule K⟦X⟧ M}
    (c : HasCyclicStep z F m a u v (L.restrictScalars K))
    (cpz : Commute p z) (cpF : Commute p F) (e : F * z = p * z * F)
    (hp : p • L.restrictScalars K = L.restrictScalars K)
    (hx : ∀ x, z x = (PowerSeries.X : K⟦X⟧) • x)
    (V : Submodule D M)
    [L.IsFullLattice D] {σ : D →+* D} [RingHomSurjective σ]
    (hs : ∀ a x, F (a • x) = σ a • F x) (hV : Set.MapsTo F V V)

include c cpz cpF e hp hx hs hV

/-- Forward invariance suffices for divisibility of both generic ranks,
even with a nontrivial automorphism of the Laurent field. -/
theorem dvd_finrank_of_mapsTo :
    m ∣ finrank D V ∧ m ∣ finrank D (M ⧸ V) := by
  have : Module.Finite D M := Module.Finite.of_isFullLattice L
  have hF := V.smul_restrictScalars_eq_of_mapsTo hs hV
  exact ⟨⟨_, c.finrank_invariant cpz cpF e hp hx V hF⟩,
    ⟨_, c.finrank_quotient cpz cpF e hp hx V hF⟩⟩

/-- A factor of generic rank equal to the period has no nonzero proper
invariant subspace. -/
theorem eq_bot_or_top_of_finrank_eq_period (hr : finrank D M = m) : V = ⊥ ∨ V = ⊤ := by
  have : Module.Finite D M := Module.Finite.of_isFullLattice L
  by_cases hv : finrank D V = 0
  · exact Or.inl (Submodule.finrank_eq_zero.mp hv)
  have he := (c.dvd_finrank_of_mapsTo cpz cpF e hp hx V hs hV).1
  apply Or.inr
  exact V.eq_top_of_finrank_eq (le_antisymm V.finrank_le (hr.symm ▸ Nat.le_of_dvd
    (Nat.pos_of_ne_zero hv) he))

end QPainleve.ToricQConnection.HasCyclicStep
