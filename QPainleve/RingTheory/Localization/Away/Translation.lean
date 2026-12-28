/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Localization.Away.LatticeOrder
public import QPainleve.Dynamics.PeriodicTranslation

/-! # Vanishing for unequal rates of translation in a localization -/

public section

open scoped Pointwise
open Submodule Function

namespace LinearMap

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    {P : Submodule R M} {Q : Submodule R N} {f : M →ₗ[S] N}

/-- Simultaneous scaling of both lattices does not affect the order bound. -/
theorem image_zpow_smul_subset_iff (z : Sˣ) (i j : ℤ) :
    f '' (↑(z ^ i • P) : Set M) ⊆ (↑(z ^ (i + j) • Q) : Set N) ↔
      f '' (P : Set M) ⊆ (↑(z ^ j • Q) : Set N) := by
  change f '' (z ^ i • (P : Set M)) ⊆ z ^ (i + j) • (Q : Set N) ↔
    f '' (P : Set M) ⊆ z ^ j • (Q : Set N)
  rw [zpow_add, mul_smul, Set.image_smul_comm f (z ^ i) _
    (fun x ↦ by rw [Units.smul_def, Units.smul_def, map_smul]),
    Set.smul_set_subset_smul_set_iff]

/-- At unequal rates a horizontal map vanishes on the source lattice.
It suffices that its image lie in the localized span of the target lattice. -/
theorem map_eq_bot_of_shift_ne {r : R} [IsLocalization.Away r S] {z : Sˣ}
    (hz : (z : S) = algebraMap R S r) (hp : P.FG)
    (hq : f '' (P : Set M) ⊆ span S (Q : Set N)) (hsep : IsHausdorff (Ideal.span {r}) Q)
    {F : M → M} {G : N → N} {m n : ℕ} {a b : ℤ}
    (hf : Semiconj f F G) (hg : Injective G)
    (hF : ∀ i : ℤ, F^[m] '' (↑(z ^ i • P) : Set M) = ↑(z ^ (i + a) • P))
    (hG : ∀ i : ℤ, G^[n] '' (↑(z ^ i • Q) : Set N) = ↑(z ^ (i + b) • Q))
    (hne : (n : ℤ) * a ≠ (m : ℤ) * b) :
    P.map (f.restrictScalars R) = ⊥ := by
  by_contra h
  obtain ⟨c, hc⟩ := (hp.map (f.restrictScalars R)).exists_isGreatest_le_zpow_smul hz h
    (Q := Q) hq hsep
  apply hne
  refine hf.shift_mul_eq_of_isGreatest hg
    (P := fun i ↦ ↑(z ^ i • P)) (Q := fun i ↦ ↑(z ^ i • Q))
    hF hG (fun i j ↦ ?_) (c := c) ?_
  · rw [zpow_zero, one_smul]
    exact image_zpow_smul_subset_iff z i j
  · rw [zpow_zero, one_smul]
    exact hc

end LinearMap
