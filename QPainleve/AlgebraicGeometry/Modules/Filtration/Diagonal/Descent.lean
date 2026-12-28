/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Index
import QPainleve.AlgebraicGeometry.Modules.Subobject.Subquotient
import QPainleve.AlgebraicGeometry.Sites.Fpqc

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

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*} [Fintype I]
    {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}

/-- Any flat base change preserves a witness to the index condition. -/
theorem HasDiagonalIndex.pullback (h : HasDiagonalIndex P d e) (g : T ⟶ Y) [Flat g] :
    HasDiagonalIndex (fun i n ↦ pulled g (P i n)) d e := by
  obtain ⟨n, r, hr, he⟩ := hasDiagonalIndex_iff.mp h
  exact hasDiagonalIndex_iff.mpr ⟨n, r, hr.baseChange g (by infer_instance), he⟩

variable (ha : ∀ i, Antitone (P i))
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))
    {J : Type*} {S : J → Scheme.{u}} (p : ∀ j, S j ⟶ Y)
    (hp : Sieve.ofArrows S p ∈ Scheme.fpqcTopology Y)
    [M.IsQuasicoherent] [∀ j, Flat (p j)]

include ha hg hp

/-- Descend over a finite flat fpqc family, with no compactness condition on
the base. The numerical hypothesis only matters for the empty family: there
must exist at least one nonnegative candidate rank. -/
theorem hasDiagonalIndex_of_forall_pulled [Finite J]
    (he : ∃ n : ℕ, 0 ≤ e + n * ∑ i, (d i : ℤ))
    (h : ∀ j, HasDiagonalIndex (fun i n ↦ pulled (p j) (P i n)) d e) :
    HasDiagonalIndex P d e := by
  obtain ⟨a, ha'⟩ := he
  choose n hn using fun j ↦ (h j).eventually_uniform
    (fun i ↦ (pulled_mono (p j)).comp_antitone (ha i)) fun i k ↦
      (isVectorBundleOfRank (S j) (d i)).prop_of_iso
        (pulledCokernelIso (p j) (ha i (Int.le_add_one (le_refl k))) (by infer_instance))
        (isVectorBundleOfRank_pullback (p j) (hg i k))
  obtain ⟨b, hb⟩ := (Set.finite_range n).bddAbove
  let m := max a b
  let r := (e + m * ∑ i, (d i : ℤ)).toNat
  have hr : (r : ℤ) = e + m * ∑ i, (d i : ℤ) :=
    Int.toNat_of_nonneg (ha'.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (le_max_left a b)) (by positivity)) _))
  refine hasDiagonalIndex_iff.mpr ⟨m, r, ?_, hr⟩
  have H := (epi_quotientDiagonal_rank_iff (fun i ↦ P i (-(m : ℤ))) p hp r).mpr
  suffices Epi (quotientDiagonal (fun i ↦ P i (-(m : ℤ)))) ∧
      isVectorBundleOfRank Y r (⨅ i, P i (-(m : ℤ)) : Subobject M) from ⟨this.1, this.2⟩
  apply H
  intro j
  obtain ⟨s, hs, hs'⟩ := hn j m ((hb (Set.mem_range_self j)).trans (le_max_right _ _))
  have : s = r := Int.ofNat_inj.mp (hs'.trans hr.symm)
  subst s
  exact ⟨hs.epi, hs.rank⟩

/-- Over a quasi-compact base one may test the index on a flat fpqc family
of arbitrary size, in particular on an fppf cover. -/
theorem hasDiagonalIndex_iff_forall_pulled [CompactSpace Y]
    (he : ∃ n : ℕ, 0 ≤ e + n * ∑ i, (d i : ℤ)) :
    HasDiagonalIndex P d e ↔ ∀ j, HasDiagonalIndex (fun i n ↦ pulled (p j) (P i n)) d e := by
  refine ⟨fun h j ↦ h.pullback (p j), fun h ↦ ?_⟩
  obtain ⟨t, ht⟩ := Scheme.exists_finset_of_mem_fpqcTopology p hp
  exact hasDiagonalIndex_of_forall_pulled ha hg (fun j : t ↦ p j) ht he fun j ↦ h j

end AlgebraicGeometry.Scheme.Modules.Filtration
