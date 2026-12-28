/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.RingTheory.AdicCompletion.Basic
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

variable {R S V : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    {r : R} {z : Sˣ} (hz : (z : S) = algebraMap R S r)
    {P Q : Submodule R V}

include hz

/-- Separatedness of the lattice implies separatedness of the entire
chain of translates inside the ambient module. -/
theorem iInf_zpow_smul_eq_bot (h : IsHausdorff (Ideal.span {r}) Q) :
    ⨅ n : ℤ, z ^ n • Q = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  have hmem := (mem_iInf _).mp hx
  have hxQ : x ∈ Q := by simpa using hmem 0
  have hx' : (⟨x, hxQ⟩ : Q) ∈ ⨅ n : ℕ, (r ^ n • ⊤ : Submodule R Q) := by
    refine (mem_iInf _).mpr fun n ↦ ?_
    have hn := hmem (n : ℤ)
    rw [zpow_natCast, units_smul_eq_smul_of_val_eq (c := r ^ n)
      (by rw [Units.val_pow_eq_pow_val, hz, map_pow])] at hn
    obtain ⟨y, hy, he⟩ := (mem_smul_pointwise_iff_exists ..).mp hn
    exact (mem_smul_pointwise_iff_exists ..).mpr ⟨⟨y, hy⟩, mem_top, Subtype.ext he⟩
  rw [h.iInf_pow_smul_top_eq_bot_of_span_singleton, mem_bot] at hx'
  exact (mem_bot _).mpr (congrArg Subtype.val hx')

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
