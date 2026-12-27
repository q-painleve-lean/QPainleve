/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.Pure.Basic

/-!
# Affine toric filtration conditions

Purity keeps each inclusion injective under every scalar extension.
The comparison of a window with its scalar extension is imposed only
at positive Euler characteristic, with no comparison at zero.
-/

public section

namespace QPainleve.ToricQConnection

variable {ι : Type*} {R : Type*} [CommRing R]

universe w

variable [Fintype ι] {M : Type*} [AddCommGroup M] [Module R M]

/-- At Euler characteristic zero no comparison with the old intersection
is imposed. Otherwise use the intersection recomputed over S. -/
structure WindowCondition (S : Type*) [CommRing S] [Algebra R S] (χ : ℤ)
    (U : ι → Submodule R M) : Prop where
  finite : 0 < χ → Module.Finite R (↥(⨅ i, U i))
  projective : 0 < χ → Module.Projective R (↥(⨅ i, U i))
  rank : 0 < χ → ∀ p : PrimeSpectrum R,
    Module.rankAtStalk (↥(⨅ i, U i)) p = χ.toNat
  injective : 0 < χ → (⨅ i, U i).subtype.IsPure
  comparison : 0 < χ → (⨅ i, U i).baseChange S = ⨅ i, (U i).baseChange S
  vanish : χ < 0 → (⨅ i, (U i).baseChange S) = ⊥

/-- The universal conditions on the steps alone are shared by the intrinsic
filtration and its description in a trivialization. -/
structure UniversalSteps (d : ι → ℤ) (P : ι → ℤ → Submodule R M) : Prop where
  antitone : ∀ i, Antitone (P i)
  injective : ∀ i n, (P i n).subtype.IsPure
  exhaustive : ∀ i, (⨆ n, P i n) = ⊤
  separated : ∀ (S : Type w) [CommRing S] [Algebra R S] i,
    (⨅ n, (P i n).baseChange S) = ⊥
  windows : ∀ (S : Type w) [CommRing S] [Algebra R S] (u : ι → ℤ),
    WindowCondition S (1 - u ⬝ᵥ d) (fun i ↦ P i (u i))

/-- Conditions on a filtration of a fixed module with given homogeneous
operators and center operators, in a trivialization over an affine base.
Relations between operators are independent of these filtration conditions. -/
structure HasToricFiltration {Λ : Type*} (A : Λ → Module.End R M) (wgt : Λ → ι → ℤ)
    (Z : ι → Module.End R M) (d : ι → ℤ) (q : Rˣ) (t : ι → Rˣ)
    (P : ι → ℤ → Submodule R M) : Prop where
  antitone : ∀ i, Antitone (P i)
  injective : ∀ i n, (P i n).subtype.IsPure
  exhaustive : ∀ i, (⨆ n, P i n) = ⊤
  separated : ∀ (S : Type w) [CommRing S] [Algebra R S] i,
    (⨅ n, (P i n).baseChange S) = ⊥
  homogeneous : ∀ l i n, (P i n).map (A l) = P i (n + wgt l i)
  scalar : ∀ i (n : ℤ), ∀ x ∈ P i n, Z i x - (↑(t i * q ^ n) : R) • x ∈ P i (n + 1)
  windows : ∀ (S : Type w) [CommRing S] [Algebra R S] (u : ι → ℤ),
    WindowCondition S (1 - u ⬝ᵥ d) (fun i ↦ P i (u i))

/-- Extract the conditions shared with the weight-line formulation.
The seven arguments of the affine constructor stay in their original order. -/
theorem HasToricFiltration.toUniversalSteps {Λ : Type*} {A : Λ → Module.End R M}
    {wgt : Λ → ι → ℤ} {Z : ι → Module.End R M} {d : ι → ℤ} {q : Rˣ} {t : ι → Rˣ}
    {P : ι → ℤ → Submodule R M} (h : HasToricFiltration.{w} A wgt Z d q t P) :
    UniversalSteps.{w} d P :=
  ⟨h.antitone, h.injective, h.exhaustive, h.separated, h.windows⟩

end QPainleve.ToricQConnection
