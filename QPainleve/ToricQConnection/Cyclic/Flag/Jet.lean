/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Translate
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Rank.Basic
import QPainleve.LinearAlgebra.Quotient.Subquotient.Flag
import TauCeti.Algebra.BigOperators.Fin

/-! # The finite jet spaces for cyclic flag tests

For a map with bounded poles, testing a stage amounts to taking the map
from the stage modulo a sufficiently deep lattice to the pole lattice
modulo the target stage. The ranks below count the partial periods at
the ends as well as the intervening full periods.
-/

public section

open scoped Pointwise
open Submodule Module LinearEquiv

namespace QPainleve.ToricQConnection

variable {r : ℕ}

/-- Count the grades between stage `i` and stage `j` at distance `n`.
The multiplicities need not be positive. -/
def cyclicJetRank (d : Fin r → ℕ) (n : ℕ) (i j : Fin (r + 1)) : ℕ :=
  if n = 0 then ∑ l : Fin r with j ≤ l.castSucc ∧ l.succ ≤ i, d l
  else (∑ l : Fin r with l.succ ≤ i, d l) + (n - 1) * (∑ l, d l) +
    ∑ l : Fin r with j ≤ l.castSucc, d l

/-- The two endpoint contributions and the full intermediate degrees,
with a separate interval count when both steps are in one degree. -/
theorem cyclicJetRank_def (d : Fin r → ℕ) (n : ℕ) (i j : Fin (r + 1)) :
    cyclicJetRank d n i j =
      if n = 0 then ∑ l : Fin r with j ≤ l.castSucc ∧ l.succ ≤ i, d l
      else (∑ l : Fin r with l.succ ≤ i, d l) + (n - 1) * (∑ l, d l) +
        ∑ l : Fin r with j ≤ l.castSucc, d l := (rfl)

@[simp] theorem cyclicJetRank_zero (d : Fin r → ℕ) (i j : Fin (r + 1)) :
    cyclicJetRank d 0 i j = ∑ l : Fin r with j ≤ l.castSucc ∧ l.succ ≤ i, d l := by
  simp [cyclicJetRank_def]

@[simp] theorem cyclicJetRank_succ (d : Fin r → ℕ) (n : ℕ) (i j : Fin (r + 1)) :
    cyclicJetRank d (n + 1) i j =
      (∑ l : Fin r with l.succ ≤ i, d l) + n * (∑ l, d l) +
        ∑ l : Fin r with j ≤ l.castSucc, d l := by
  simp [cyclicJetRank_def]

/-- At the same position in both flags only full degrees contribute. -/
@[simp high] theorem cyclicJetRank_self (d : Fin r → ℕ) (n : ℕ) (i : Fin (r + 1)) :
    cyclicJetRank d n i i = n * (∑ l, d l) := by
  cases n with
  | zero =>
    rw [cyclicJetRank_zero, zero_mul]
    exact Fin.sum_filter_le_castSucc_and_succ_le_eq_zero_of_le le_rfl d
  | succ n =>
    have hs := Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin r ↦ l.succ ≤ i) d
    simp only [not_le, ← Fin.le_castSucc_iff] at hs
    rw [cyclicJetRank_succ, add_right_comm, hs, add_comm, Nat.succ_mul]

namespace HasCyclicFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : Submodule R M} {C : Fin (r + 1) → Submodule R M}
    (h : HasCyclicFlag p z F m a u v t d L C)

local notation "T" => z ^ u * F ^ v

include h

/-- The quotient of the degree-`k` lattice by stage `j` at degree `k+n`
is finite projective. Its rank counts `n` full periods and the tail after `j`. -/
theorem finite_projective_rankAtStalk_lattice_subquotient (k : ℤ) (n : ℕ) (j : Fin (r + 1)) :
    let U := (T) ^ k • L
    let V := (T) ^ (k + n) • C j
    V ≤ U ∧ Module.Finite R (U.Subquotient V) ∧ Module.Projective R (U.Subquotient V) ∧
      ∀ x : PrimeSpectrum R, rankAtStalk (U.Subquotient V) x =
        n * (∑ i, d i) + ∑ i : Fin r with j ≤ i.castSucc, d i := by
  dsimp only
  induction n generalizing k with
  | zero =>
    have H := (h.shift k).flag
    have e := H.finite_projective_rankAtStalk_subquotient j (Fin.last r)
    rw [H.last] at e
    rw [Nat.cast_zero, add_zero]
    simpa [Fin.le_last] using And.intro (H.mem_Icc j).2 e
  | succ n ih =>
    rw [show k + (↑(n + 1 : ℕ) : ℤ) = k + 1 + n by omega]
    obtain ⟨hl, hf, ht, hr⟩ := ih (k + 1)
    have H := (h.shift k).flag
    have e := H.finite_projective_rankAtStalk_subquotient 0 (Fin.last r)
    rw [H.first, H.last, ← mul_smul, ← zpow_one_add, add_comm 1 k] at e
    obtain ⟨hf', ht', hr'⟩ := e
    have hu := h.cyclic.antitone (show k ≤ k + 1 by omega)
    obtain ⟨hfin, hproj, hadd⟩ := finite_projective_rankAtStalk_subquotient_trans (R := R) hu hl
    refine ⟨hl.trans hu, hfin, hproj, fun x ↦ ?_⟩
    rw [hadd, hr, hr', Nat.succ_mul]
    simp [Fin.le_last]
    ac_rfl

/-- A jet between two stages in distinct periods is finite projective.
Taking the last stage for `j` gives the quotient of a source stage by a
deeper lattice, including the case of adjacent degrees. -/
theorem finite_projective_rankAtStalk_stage_subquotient (k : ℤ) (n : ℕ) (i j : Fin (r + 1)) :
    let U := (T) ^ k • C i
    let V := (T) ^ (k + 1 + n) • C j
    V ≤ U ∧ Module.Finite R (U.Subquotient V) ∧ Module.Projective R (U.Subquotient V) ∧
      ∀ x : PrimeSpectrum R, rankAtStalk (U.Subquotient V) x =
        cyclicJetRank d (n + 1) i j := by
  dsimp only
  obtain ⟨hl, hf, ht, hr⟩ := h.finite_projective_rankAtStalk_lattice_subquotient (k + 1) n j
  have H := (h.shift k).flag
  have e := H.finite_projective_rankAtStalk_subquotient 0 i
  have hu := (H.mem_Icc i).1
  rw [H.first] at e
  rw [← mul_smul, ← zpow_one_add, add_comm 1 k] at e hu
  obtain ⟨hf', ht', hr'⟩ := e
  obtain ⟨hfin, hproj, hadd⟩ := finite_projective_rankAtStalk_subquotient_trans (R := R) hu hl
  refine ⟨hl.trans hu, hfin, hproj, fun x ↦ ?_⟩
  rw [hadd, hr, hr', cyclicJetRank_succ]
  simp
  ac_rfl

/-- A full period starting at any intermediate step has the same
rank. Its initial and terminal fragments partition the ordered flag. -/
theorem finite_projective_rankAtStalk_period (hm : 0 < m) (k : ℤ) (j : Fin (r + 1)) :
    let U := (T) ^ k • C j
    Module.Finite R (U.Subquotient (z • U)) ∧ Module.Projective R (U.Subquotient (z • U)) ∧
      ∀ x : PrimeSpectrum R, rankAtStalk (U.Subquotient (z • U)) x = m * ∑ i, d i := by
  have H := h.finite_projective_rankAtStalk_stage_subquotient k (m - 1) j j
  have he := MonomialFiber.variable_smul_parameter (smulOfUnit_commute p z)
    (smulOfUnit_commute p F) h.relation (smulOfUnit_smul p (C j)) h.cyclic.bezout (h.turn j) k
  dsimp only at H ⊢
  rw [show k + 1 + (↑(m - 1 : ℕ) : ℤ) = k + m by omega, ← he] at H
  refine ⟨H.2.1, H.2.2.1, fun x ↦ ?_⟩
  rw [H.2.2.2, cyclicJetRank_self, Nat.sub_add_cancel hm]

end HasCyclicFlag

end QPainleve.ToricQConnection
