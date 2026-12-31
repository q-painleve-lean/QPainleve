/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic
public import QPainleve.LinearAlgebra.Exact.Rank
import TauCeti.Algebra.BigOperators.Fin

/-! # Stalk ranks of intervals in finite increasing flags -/

public section

open Module Submodule

variable {R A M : Type*} [CommRing R] [Ring A] [SMul R A] [AddCommGroup M]
    [Module A M] [Module R M] [IsScalarTower R A M]

namespace Submodule

/-- Two consecutive finite flat subquotients give a finite flat total
subquotient whose stalk ranks are the sums of the two stalk ranks. -/
theorem finite_flat_rankAtStalk_subquotient_trans
    {U L V : Submodule A M} (hu : L ≤ U) (hl : V ≤ L)
    [Module.Finite R (L.Subquotient V)] [Module.Flat R (L.Subquotient V)]
    [Module.Finite R (U.Subquotient L)] [Module.Flat R (U.Subquotient L)] :
    Module.Finite R (U.Subquotient V) ∧ Module.Flat R (U.Subquotient V) ∧
      ∀ x : PrimeSpectrum R, rankAtStalk (U.Subquotient V) x =
        rankAtStalk (L.Subquotient V) x + rankAtStalk (U.Subquotient L) x := by
  have hfin := finite_subquotient_trans (R := R) hu hl
  have hflat := flat_subquotient_trans (R := R) hu hl
  obtain ⟨he, hi, hs⟩ := Subquotient.shortExact_restrictScalars R hu hl
  exact ⟨hfin, hflat, he.rankAtStalk_eq_add_of_flat hi hs⟩

/-- Two consecutive finite projective subquotients give a finite projective
total subquotient with additive stalk ranks over the ground ring. -/
theorem finite_projective_rankAtStalk_subquotient_trans
    {U L V : Submodule A M} (hu : L ≤ U) (hl : V ≤ L)
    [Module.Finite R (L.Subquotient V)] [Module.Projective R (L.Subquotient V)]
    [Module.Finite R (U.Subquotient L)] [Module.Projective R (U.Subquotient L)] :
    Module.Finite R (U.Subquotient V) ∧ Module.Projective R (U.Subquotient V) ∧
      ∀ x : PrimeSpectrum R, rankAtStalk (U.Subquotient V) x =
        rankAtStalk (L.Subquotient V) x + rankAtStalk (U.Subquotient L) x := by
  obtain ⟨hfin, _, hadd⟩ := finite_flat_rankAtStalk_subquotient_trans (R := R) hu hl
  exact ⟨hfin, projective_subquotient_trans hu hl, hadd⟩

end Submodule

/-- If the steps of an increasing flag are finite flat over the ground
ring, every interval is finite flat with rank the sum of its step ranks.
For reversed endpoints both the subquotient and the sum are zero. -/
theorem Monotone.finite_flat_rankAtStalk_subquotient
    {n : ℕ} {F : Fin (n + 1) → Submodule A M} (h : Monotone F)
    (hf : ∀ i : Fin n, Module.Finite R ((F i.succ).Subquotient (F i.castSucc)))
    (hl : ∀ i : Fin n, Module.Flat R ((F i.succ).Subquotient (F i.castSucc)))
    (j k : Fin (n + 1)) :
    Module.Finite R ((F k).Subquotient (F j)) ∧ Module.Flat R ((F k).Subquotient (F j)) ∧
      ∀ p : PrimeSpectrum R, rankAtStalk ((F k).Subquotient (F j)) p =
        ∑ i : Fin n with j ≤ i.castSucc ∧ i.succ ≤ k,
          rankAtStalk ((F i.succ).Subquotient (F i.castSucc)) p := by
  induction j using Fin.reverseInduction with
  | last =>
    have := Subquotient.subsingleton_iff.mpr (h (Fin.le_last k))
    refine ⟨inferInstance, inferInstance, fun p ↦ ?_⟩
    simp [rankAtStalk_eq_zero_of_subsingleton]
  | cast i ih =>
    rcases le_or_gt k i.castSucc with hk | hk
    · have := Subquotient.subsingleton_iff.mpr (h hk)
      refine ⟨inferInstance, inferInstance, fun p ↦ ?_⟩
      rw [Fin.sum_filter_le_castSucc_and_succ_le_eq_zero_of_le hk,
        rankAtStalk_eq_zero_of_subsingleton]
      rfl
    obtain ⟨hf', hl', hr⟩ := ih
    have := hf i
    have := hl i
    have h₁ := h (show i.succ ≤ k from hk)
    have h₂ := h (Fin.castSucc_le_succ i)
    obtain ⟨hfin, hflat, hadd⟩ := finite_flat_rankAtStalk_subquotient_trans (R := R) h₁ h₂
    refine ⟨hfin, hflat, fun p ↦ ?_⟩
    have hset : (Finset.univ.filter fun l : Fin n ↦ i.castSucc ≤ l.castSucc ∧ l.succ ≤ k) =
        insert i (Finset.univ.filter fun l : Fin n ↦ i.succ ≤ l.castSucc ∧ l.succ ≤ k) := by
      ext l
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff] at hk ⊢
      omega
    rw [hadd p, hr p, hset, Finset.sum_insert (by simp)]
