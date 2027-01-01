/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdicCompletion.Separated
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Order.Int.LeastGreatest

/-!
# Order of a submodule in a lattice after inverting one element

If the target lattice is separated and spans the localization, each
nonzero finitely generated submodule has a greatest order of inclusion.
Neither the ring nor its localization has to be a domain.
-/

public section

open scoped Pointwise

namespace Submodule

section

variable {R S V : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid V] [Module R V] [Module S V] [IsScalarTower R S V]
    {r : R} {z : Sˣ} (hz : (z : S) = algebraMap R S r)
    {P Q : Submodule R V}

include hz

/-- Uniformly clear denominators on a finitely generated submodule
contained in the localized span of the target. -/
theorem FG.exists_le_zpow_smul [IsLocalization.Away r S] (hp : P.FG)
    (hq : (P : Set V) ⊆ span S (Q : Set V)) : ∃ n : ℤ, P ≤ z ^ n • Q := by
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hp.exists_smul_mem_of_le_span (Submonoid.powers r) hq
  refine ⟨-(n : ℤ), fun x hx ↦ ?_⟩
  apply (mem_pointwise_smul_iff_inv_smul_mem (g := z ^ (-(n : ℤ))) (N := Q)).mpr
  rw [zpow_neg, inv_inv, zpow_natCast,
    Units.smul_def, Units.val_pow_eq_pow_val, hz, ← map_pow, algebraMap_smul]
  exact hn x hx

/-- The order filtration of a spanning submodule is exhaustive. -/
theorem iSup_zpow_smul_eq_top_of_span_eq_top [IsLocalization.Away r S]
    (hp : span S (P : Set V) = ⊤) : ⨆ n : ℤ, z ^ n • P = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, hi⟩ := (fg_span_singleton (R := R) x).exists_le_zpow_smul hz (Q := P)
    (by rw [hp]; exact fun _ _ ↦ mem_top)
  exact le_iSup (fun n : ℤ ↦ z ^ n • P) i (hi (mem_span_singleton_self x))

end

variable {R S V : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    {r : R} {z : Sˣ} (hz : (z : S) = algebraMap R S r)
    {P Q : Submodule R V}

include hz

/-- The order of inclusion is attained for every nonzero finite module
in the localized span of a separated lattice. -/
theorem FG.exists_isGreatest_le_zpow_smul [IsLocalization.Away r S] (hp : P.FG)
    (hne : P ≠ ⊥) (hq : (P : Set V) ⊆ span S (Q : Set V))
    (h : IsHausdorff (Ideal.span {r}) Q) :
    ∃ n : ℤ, IsGreatest {i : ℤ | P ≤ z ^ i • Q} n := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ¬ P ≤ z ^ n • Q := by
    by_contra! hle
    exact hne (eq_bot_iff.mpr ((le_iInf hle).trans_eq (iInf_zpow_smul_eq_bot hz h)))
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd
    ⟨n, fun i hi ↦ le_of_not_ge fun hni ↦ hn (hi.trans (zpow_smul_le_zpow_smul hz hni Q))⟩
    (hp.exists_le_zpow_smul hz hq)
  exact ⟨k, hk, fun i hi ↦ hmax i hi⟩

end Submodule
