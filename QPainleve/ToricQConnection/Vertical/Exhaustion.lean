/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection
import QPainleve.Algebra.Module.Filtration.Translates
import QPainleve.LinearAlgebra.Submodule.IntervalGluing

/-!
# Intertwiners from a vertical lattice

A map out of one lattice extends uniquely to an intertwiner if it
respects the shift wherever both the vector and its image lie in the lattice.
-/

public section

open Submodule

namespace QPainleve.ToricQConnection

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {P : ι → ℤ → Submodule R M} {F : M ≃ₗ[R] M} {a : ι → ℤ}
  (hf : ∀ i k, (P i k).map F.toLinearMap = P i (k + a i))
  (ha : ∀ i, Antitone (P i))
variable [Finite ι]
  {D : Module.End R M} {e : ι → ℤ → R}
  (hc : ∀ i k, ∀ x ∈ P i k, D x - e i k • x ∈ P i (k + 1))
  (hs : ∀ i j, a i < 0 → 0 < a j → ∀ m n, IsUnit (e i m - e j n))

include hf ha hc hs

/-- A semilinear map from one vertical lattice extends uniquely to the full
module if it intertwines the shift on the single overlap where it is defined.
The target needs only an automorphism, with no chosen filtrations. -/
theorem existsUnique_vertical_semiconj {S N : Type*} [Ring S] [AddCommGroup N]
    [Module S N] {σ : R →+* S} (hne : ∀ i, a i ≠ 0) (hex : ∀ i, ⨆ k, P i k = ⊤)
    (l : ι → ℤ) (G : N ≃ₗ[S] N) (f : intersectionStep P l →ₛₗ[σ] N)
    (h : ∀ x y : intersectionStep P l, F x = y.val → f y = G (f x)) :
    ∃! g : M →ₛₗ[σ] N, (∀ x : intersectionStep P l, g x.val = f x) ∧ Function.Semiconj g F G :=
  existsUnique_semiconj_of_zpow _ F G (iSup_zpow_smul_eq_top hf ha hc hs hne hex l)
    (fun _ _ _ hij hjk ↦ (zpow_smul_eq_sup_inf hf ha hc hs l hij hjk).le)
    (fun _ _ _ hij hjk ↦ inf_zpow_smul_le hf ha l hij hjk) f h

end QPainleve.ToricQConnection
