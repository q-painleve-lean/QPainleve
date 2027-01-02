/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Rank.Basic
import QPainleve.LinearAlgebra.Quotient.Subquotient.Flag

/-! # Intervals across two adjacent scalar flags -/

public section

open Module

namespace Submodule.IsScalarFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P Q U : Submodule R M} {n m : ℕ} {T S : Module.End R M}
    {c : Fin n → R} {d : Fin n → ℕ} {a : Fin m → R}
    {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag T c d Q P F)

include H

/-- Two scalar flags meeting at a common endpoint give finite projective
intervals from a stage of the lower flag to a stage of the upper one.
The ranks add the tail of the lower flag and the head of the upper flag. -/
theorem finite_projective_rankAtStalk_subquotient_of_adjacent
    {b : Fin m → ℕ} {G : Fin (m + 1) → Submodule R M} (K : IsScalarFlag S a b U Q G)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    Module.Finite R ((F i).Subquotient (G j)) ∧
      Projective R ((F i).Subquotient (G j)) ∧
      ∀ p : PrimeSpectrum R, rankAtStalk ((F i).Subquotient (G j)) p =
        (∑ l : Fin n with l.succ ≤ i, d l) + ∑ l : Fin m with j ≤ l.castSucc, b l := by
  have h := H.finite_projective_rankAtStalk_subquotient 0 i
  have k := K.finite_projective_rankAtStalk_subquotient j (Fin.last m)
  rw [H.first] at h
  rw [K.last] at k
  obtain ⟨hf, hp, hr⟩ := h
  obtain ⟨kf, kp, kr⟩ := k
  obtain ⟨hfin, hproj, hadd⟩ := finite_projective_rankAtStalk_subquotient_trans
    (R := R) (H.mem_Icc i).1 (K.mem_Icc j).2
  refine ⟨hfin, hproj, fun p ↦ ?_⟩
  rw [hadd, hr, kr, add_comm]
  simp [Fin.le_last]

/-- At matching positions in adjacent flags of the same multiplicities
the interval has the full rank, independently of the two operators. -/
theorem finite_projective_rankAtStalk_subquotient_same_stage
    {a : Fin n → R} {G : Fin (n + 1) → Submodule R M} (K : IsScalarFlag S a d U Q G)
    (j : Fin (n + 1)) :
    Module.Finite R ((F j).Subquotient (G j)) ∧
      Projective R ((F j).Subquotient (G j)) ∧
      ∀ p : PrimeSpectrum R, rankAtStalk ((F j).Subquotient (G j)) p = ∑ l, d l := by
  obtain ⟨hf, hp, hr⟩ := H.finite_projective_rankAtStalk_subquotient_of_adjacent K j j
  refine ⟨hf, hp, fun p ↦ (hr p).trans ?_⟩
  simpa only [not_le, ← Fin.le_castSucc_iff] using
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n ↦ l.succ ≤ j) d

end Submodule.IsScalarFlag
