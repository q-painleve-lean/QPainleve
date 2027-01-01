/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Localization.Away.LatticeOrder
public import QPainleve.Dynamics.PeriodicTranslation
import QPainleve.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Group.Action.Pow

/-! # Vanishing for unequal rates of translation in a localization -/

public section

open scoped Pointwise
open Submodule Function

namespace LinearMap

/-- A horizontal map cannot have nonzero image on a set moving at
a different rate from a separated target lattice. Only the span of
the image must be finite over the target order. The source and target
coefficient rings may differ. -/
theorem span_image_eq_bot_of_shift_ne
    {A R S M N : Type*} [Semiring A] [CommRing R] [CommRing S] [Algebra R S]
    [AddCommMonoid M] [Module A M] [AddCommGroup N] [Module A N]
    [Module R N] [Module S N] [IsScalarTower R S N]
    {P : Set M} {Q : Submodule R N} {f : M →ₗ[A] N}
    {r : R} [IsLocalization.Away r S] {z : Sˣ} {w : Aˣ}
    (hz : (z : S) = algebraMap R S r)
    (hw : ∀ x : N, w • x = z • x)
    (hp : (span R (f '' P)).FG)
    (hq : f '' P ⊆ span S (Q : Set N)) (hsep : IsHausdorff (Ideal.span {r}) Q)
    {F : M → M} {G : N → N} {m n : ℕ} {a b : ℤ}
    (hf : Semiconj f F G) (hg : Injective G)
    (hF : ∀ i : ℤ, F^[m] '' (w ^ i • P) = w ^ (i + a) • P)
    (hG : ∀ i : ℤ, G^[n] '' (↑(z ^ i • Q) : Set N) = ↑(z ^ (i + b) • Q))
    (hne : (n : ℤ) * a ≠ (m : ℤ) * b) :
    span R (f '' P) = ⊥ := by
  by_contra h
  have hle : span R (f '' P) ≤ (span S (Q : Set N)).restrictScalars R := span_le.mpr hq
  obtain ⟨c, hc⟩ := hp.exists_isGreatest_le_zpow_smul hz h (Q := Q) hle hsep
  have hw' (k : ℤ) (x : N) : w ^ k • x = z ^ k • x :=
    TauCeti.apply_zpow_smul (f := _root_.id) (a := w) (b := z) hw k x
  have he (k : ℤ) : (↑(z ^ k • Q) : Set N) = w ^ k • (Q : Set N) :=
    congrArg (· '' (Q : Set N)) (funext (hw' k)).symm
  apply hne
  refine hf.shift_mul_eq_of_isGreatest hg
    (P := fun i ↦ w ^ i • P) (Q := fun i ↦ ↑(z ^ i • Q))
    hF hG (fun i j ↦ ?_) (c := c) ?_
  · rw [zpow_zero, one_smul, he, he]
    exact image_zpow_smul_subset_iff (P := P) (Q := (Q : Set N)) (f := f) w i j
  · simpa only [zpow_zero, one_smul, span_le] using hc

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    {P : Submodule R M} {Q : Submodule R N} {f : M →ₗ[S] N}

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
  have hspan : span R (f '' (P : Set M)) = P.map (f.restrictScalars R) :=
    span_eq (P.map (f.restrictScalars R))
  have he := span_image_eq_bot_of_shift_ne (P := (P : Set M)) (Q := Q) hz
    (w := z) (fun _ ↦ rfl) (hspan.symm ▸ hp.map _) hq hsep hf hg hF hG hne
  exact hspan.symm.trans he

end LinearMap
