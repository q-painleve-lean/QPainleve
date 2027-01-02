/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Index
import QPainleve.AlgebraicGeometry.Modules.Subobject.Rank
import QPainleve.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-! # Descent of the index condition

An fpqc family of flat arrows detects the existence of a single admissible
bound on a quasi-compact base. The covering arrows may start with unrelated
witnesses. The numerical condition is automatic in particular for index one.
-/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type*} [Fintype I]
    {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}

variable (ha : ∀ i, Antitone (P i))
    (hg : ∀ i n, n < 0 → isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))
    {J : Type*} {S : J → Scheme.{u}} (p : ∀ j, S j ⟶ Y)
    [∀ j, Flat (p j)]

include ha hg

/-- Finitely many local index bounds can be replaced by one cut of common rank.
The base arrows need not jointly cover. Empty components impose no tests. -/
theorem exists_common_diagonal_rank [Finite J]
    (he : ∃ n : ℕ, 0 ≤ e + n * ∑ i, (d i : ℤ))
    (h : ∀ j, Nonempty (S j) → HasDiagonalIndex (fun i n ↦ pulled (p j) (P i n)) d e) :
    ∃ n r : ℕ, (∀ j, HasDiagonalRank (fun i ↦ pulled (p j) (P i (-(n : ℤ)))) r) ∧
      (r : ℤ) = e + n * ∑ i, (d i : ℤ) := by
  have hh (j) : HasDiagonalIndex (fun i n ↦ pulled (p j) (P i n)) d e := by
    cases isEmpty_or_nonempty (S j) with
    | inl h₀ => exact hasDiagonalIndex_iff_of_isEmpty.mpr he
    | inr h₁ => exact h j h₁
  obtain ⟨a, ha'⟩ := he
  choose n hn using fun j ↦ (hh j).eventually_uniform
    (fun i ↦ (pulled_mono (p j)).comp_antitone (ha i)) fun i k hk ↦
      isVectorBundleOfRank_pulledCokernel (p j) (ha i (Int.le_add_one (le_refl k)))
        (by infer_instance) (hg i k hk)
  obtain ⟨b, hb⟩ := (Set.finite_range n).bddAbove
  let m := max a b
  let r := (e + m * ∑ i, (d i : ℤ)).toNat
  have hr : (r : ℤ) = e + m * ∑ i, (d i : ℤ) :=
    Int.toNat_of_nonneg (ha'.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (le_max_left a b)) (by positivity)) _))
  refine ⟨m, r, fun j ↦ ?_, hr⟩
  obtain ⟨s, hs, hs'⟩ := hn j m ((hb (Set.mem_range_self j)).trans (le_max_right _ _))
  have : s = r := Int.ofNat_inj.mp (hs'.trans hr.symm)
  subst s
  exact hs

variable (hp : Sieve.ofArrows S p ∈ Scheme.fpqcTopology Y) [M.IsQuasicoherent]

include hp

private theorem descend_common_diagonal_rank [Finite J]
    (he : ∃ n : ℕ, 0 ≤ e + n * ∑ i, (d i : ℤ))
    (h : ∀ j, Nonempty (S j) → HasDiagonalIndex (fun i n ↦ pulled (p j) (P i n)) d e) :
    HasDiagonalIndex P d e := by
  obtain ⟨n, r, hr, hnr⟩ :=
    exists_common_diagonal_rank ha hg p he h
  exact hasDiagonalIndex_iff.mpr ⟨n, r, (hasDiagonalRank_iff.mpr
    ((epi_quotientDiagonal_rank_iff _ p hp r).mpr fun j ↦ hasDiagonalRank_iff.mp (hr j))), hnr⟩

/-- Descend over a finite flat fpqc family, with no compactness condition on
the base. The numerical hypothesis only matters for the empty family: there
must exist at least one nonnegative candidate rank. -/
theorem hasDiagonalIndex_of_forall_pulled [Finite J]
    (he : ∃ n : ℕ, 0 ≤ e + n * ∑ i, (d i : ℤ))
    (h : ∀ j, HasDiagonalIndex (fun i n ↦ pulled (p j) (P i n)) d e) :
    HasDiagonalIndex P d e :=
  descend_common_diagonal_rank ha hg p hp he fun j _ ↦ h j

/-- On a nonempty scheme, a finite flat fpqc family only needs to
provide index witnesses on its nonempty members. -/
theorem hasDiagonalIndex_of_forall_pulled_nonempty [Nonempty Y] [Finite J]
    (h : ∀ j, Nonempty (S j) → HasDiagonalIndex (fun i n ↦ pulled (p j) (P i n)) d e) :
    HasDiagonalIndex P d e := by
  obtain ⟨x⟩ := ‹Nonempty Y›
  obtain ⟨j, y, -⟩ := TauCeti.AlgebraicGeometry.Scheme.jointlySurjective_of_mem_fpqcTopology hp x
  obtain ⟨n, r, -, hr⟩ := hasDiagonalIndex_iff.mp (h j ⟨y⟩)
  have hn : ∃ n : ℕ, 0 ≤ e + n * ∑ i, (d i : ℤ) := ⟨n, hr ▸ Int.natCast_nonneg r⟩
  exact descend_common_diagonal_rank ha hg p hp hn h

/-- Over a quasi-compact base one may test the index on a flat fpqc family
of arbitrary size, in particular on an fppf cover. -/
theorem hasDiagonalIndex_iff_forall_pulled [CompactSpace Y]
    (he : ∃ n : ℕ, 0 ≤ e + n * ∑ i, (d i : ℤ)) :
    HasDiagonalIndex P d e ↔ ∀ j, HasDiagonalIndex (fun i n ↦ pulled (p j) (P i n)) d e := by
  refine ⟨fun h j ↦ h.pullback (p j), fun h ↦ ?_⟩
  obtain ⟨t, ht⟩ := Scheme.exists_finset_of_mem_fpqcTopology p hp
  exact hasDiagonalIndex_of_forall_pulled ha hg (fun j : t ↦ p j) ht he fun j ↦ h j

end AlgebraicGeometry.Scheme.Modules.Filtration
