/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Index.Basic
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank
import QPainleve.Algebra.Module.Filtration.Diagonal.Weighted
import TauCeti.RingTheory.Flat.Pi

/-!
# The index of a family of filtrations

An index witness consists of a uniform bound and the rank of the kernel
at that bound. The numerical correction uses the sum of the row weights.
-/

public section

namespace Submodule

variable {ι : Type*} [Fintype ι]

section CommRing

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- At one uniform nonpositive cut the diagonal is onto with finite
projective kernel of rank given by the index and the row weights. -/
def HasDiagonalIndex (F : ι → ℤ → Submodule R M) (d : ι → ℕ) (e : ℤ) : Prop :=
  ∃ n r : ℕ, HasDiagonalRank (fun i ↦ F i (-(n : ℤ))) r ∧
    (r : ℤ) = e + n * ∑ i, (d i : ℤ)

variable {F : ι → ℤ → Submodule R M} {d : ι → ℕ} {e : ℤ}

/-- A witness for an arbitrary signed index chooses a uniform nonpositive cut
and a matching nonnegative kernel rank. -/
theorem hasDiagonalIndex_iff :
    HasDiagonalIndex F d e ↔
      ∃ n r : ℕ, HasDiagonalRank (fun i ↦ F i (-(n : ℤ))) r ∧
        (r : ℤ) = e + n * ∑ i, (d i : ℤ) :=
  Iff.rfl

/-- For nonnegative indices the kernel rank need not be quantified separately. -/
theorem hasDiagonalIndex_natCast_iff (k : ℕ) :
    HasDiagonalIndex F d k ↔
      ∃ n : ℕ, HasDiagonalRank (fun i ↦ F i (-(n : ℤ))) (k + n * ∑ i, d i) := by
  unfold HasDiagonalIndex
  refine exists_congr fun n ↦ ?_
  simp only [← Nat.cast_sum, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_inj, exists_eq_right]

/-- Over the zero ring every cut has every rank, leaving only the
nonnegativity constraint on the candidate kernel rank. -/
@[simp] theorem hasDiagonalIndex_iff_of_subsingleton [Subsingleton R] :
    HasDiagonalIndex F d e ↔ ∃ n : ℕ, 0 ≤ e + n * ∑ i, (d i : ℤ) := by
  rw [hasDiagonalIndex_iff]
  refine exists_congr fun n ↦ ⟨fun ⟨r, _, hr⟩ ↦ hr ▸ Int.natCast_nonneg r, fun hn ↦ ?_⟩
  have := Module.subsingleton R M
  refine ⟨_, ⟨fun y ↦ ⟨0, Subsingleton.elim _ y⟩, inferInstance, inferInstance,
    fun p ↦ isEmptyElim p⟩, Int.toNat_of_nonneg hn⟩

/-- Transport the same witness along a change of ambient coordinates. -/
theorem HasDiagonalIndex.comap_equiv (H : HasDiagonalIndex F d e)
    {N : Type*} [AddCommGroup N] [Module R N] (f : N ≃ₗ[R] M) :
    HasDiagonalIndex (fun i n ↦ (F i n).comap f.toLinearMap) d e := by
  obtain ⟨n, r, hr, he⟩ := H
  exact ⟨n, r, hr.comap_equiv f, he⟩

/-- Flat principal parts at nonpositive cuts suffice for the index
condition to persist under arbitrary scalar extension. -/
theorem HasDiagonalIndex.baseChange (H : HasDiagonalIndex F d e)
    (hfl : ∀ i n, n ≤ 0 → Module.Flat R (M ⧸ F i n))
    (S : Type*) [CommRing S] [Algebra R S] :
    HasDiagonalIndex (fun i n ↦ (F i n).baseChange S) d e := by
  obtain ⟨n, r, hr, he⟩ := H
  have (i : ι) := hfl i (-(n : ℤ)) (by omega)
  exact ⟨n, r, hr.baseChange S, he⟩

section Lower

variable (ha : ∀ i, Antitone (F i))
    (hf : ∀ i n, n < 0 → Module.Finite R ((F i n).Subquotient (F i (n + 1))))
    (hp : ∀ i n, n < 0 → Module.Projective R ((F i n).Subquotient (F i (n + 1))))
    (hd : ∀ i n, n < 0 → ∀ p : PrimeSpectrum R,
      Module.rankAtStalk ((F i n).Subquotient (F i (n + 1))) p = d i)

include ha hf hp hd

/-- A witness works at all sufficiently low independent bounds, with the
rank predicted by the same signed index. -/
theorem HasDiagonalIndex.exists_lower (H : HasDiagonalIndex F d e) :
    ∃ n : ℕ, ∀ l : ι → ℤ, l ≤ (fun _ ↦ -(n : ℤ)) →
      ∃ r : ℕ, HasDiagonalRank (fun i ↦ F i (l i)) r ∧
        (r : ℤ) = e - ∑ i, l i * (d i : ℤ) := by
  obtain ⟨n, r, hc, hr⟩ := H
  have hr' : (r : ℤ) = e - ∑ i, (-(n : ℤ)) * (d i : ℤ) := by
    simpa only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, sub_neg_eq_add] using hr
  exact ⟨n, fun l hl ↦ hc.lower_index (fun i j _ _ ↦ ha i (by omega)) hl
    (fun i j hj ↦ hf i j (by have := hj.2; omega))
    (fun i j hj ↦ hp i j (by have := hj.2; omega)) d
    (fun i j hj ↦ hd i j (by have := hj.2; omega)) hr'⟩

/-- Every larger natural number is an admissible witness, with the
corresponding kernel rank. -/
theorem HasDiagonalIndex.eventually_uniform (H : HasDiagonalIndex F d e) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
      ∃ r : ℕ, HasDiagonalRank (fun i ↦ F i (-(m : ℤ))) r ∧
        (r : ℤ) = e + m * ∑ i, (d i : ℤ) := by
  obtain ⟨n, hn⟩ := H.exists_lower ha hf hp hd
  refine ⟨n, fun m hm ↦ ?_⟩
  simpa only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, sub_neg_eq_add] using
    hn (fun _ ↦ -(m : ℤ)) (fun _ ↦ neg_le_neg_iff.mpr (Int.ofNat_le.mpr hm))

/-- Over a nontrivial ring the index is uniquely determined by the
filtrations and their negative grade ranks. -/
theorem HasDiagonalIndex.unique [Nontrivial R] {e' : ℤ}
    (H : HasDiagonalIndex F d e) (H' : HasDiagonalIndex F d e') : e = e' := by
  obtain ⟨n, hn⟩ := H.eventually_uniform ha hf hp hd
  obtain ⟨m, hm⟩ := H'.eventually_uniform ha hf hp hd
  obtain ⟨r, hr, er⟩ := hn _ (le_max_left n m)
  obtain ⟨s, hs, es⟩ := hm _ (le_max_right n m)
  have hrs := hr.unique hs
  omega

end Lower

end CommRing

section Field

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {F : ι → ℤ → Submodule K V} {d : ι → ℕ} {e : ℤ}
    (ha : ∀ i, Antitone (F i)) (c : ι → ℤ)
    (hf : ∀ i n, n < max 0 (c i) → Module.Finite K ((F i n).Subquotient (F i (n + 1))))
    (hd : ∀ i n, n < max 0 (c i) → Module.finrank K ((F i n).Subquotient (F i (n + 1))) = d i)

include ha hf hd

/-- Over a field, an index witness yields finite kernel and cokernel and the
expected index at any cut, without assuming exhaustivity. -/
theorem HasDiagonalIndex.index (H : HasDiagonalIndex F d e) :
    Module.Finite K (intersectionStep F c) ∧
    Module.Finite K ((∀ i, V ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) ∧
    (filtrationDiagonal F c).index = e - ∑ i, c i * (d i : ℤ) := by
  obtain ⟨n, hn⟩ := H.exists_lower ha (fun i k hk ↦ hf i k (hk.trans_le (le_max_left _ _)))
    (fun _ _ _ ↦ inferInstance)
    (fun i k hk p ↦
      ((Module.finite_projective_rankAtStalk_iff_finrank _).mpr
        ⟨hf i k (hk.trans_le (le_max_left _ _)),
          hd i k (hk.trans_le (le_max_left _ _))⟩).2.2 p)
  let l := c ⊓ fun _ ↦ -(n : ℤ)
  obtain ⟨r, hr, he⟩ := hn l inf_le_right
  rw [hasDiagonalRank_iff_finrank, ← intersectionStep_def F l, ← filtrationDiagonal_def F l] at hr
  exact (index_filtrationDiagonal_iff_of_surjective ha (d := d) (e := e)
    (l := l) (c := c) inf_le_left
    (fun i k hk ↦ hf i k ((Finset.mem_Ico.mp hk).2.trans_le (le_max_right _ _)))
    (fun i k hk ↦ hd i k ((Finset.mem_Ico.mp hk).2.trans_le (le_max_right _ _)))
    hr.1 hr.2.1).mpr (hr.2.2.symm ▸ he)

/-- Over a field, the index condition for exhaustive filtrations is equivalent
to finite kernel, finite cokernel, and the expected index at any single cut. -/
theorem hasDiagonalIndex_iff_index (hex : ∀ i, ⨆ n, F i n = ⊤) :
    HasDiagonalIndex F d e ↔
      Module.Finite K (intersectionStep F c) ∧
      Module.Finite K ((∀ i, V ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) ∧
      (filtrationDiagonal F c).index = e - ∑ i, c i * (d i : ℤ) := by
  refine ⟨fun H ↦ H.index ha c hf hd, fun h ↦ ?_⟩
  obtain ⟨n, -, hs, hfin, he⟩ := (index_filtrationDiagonal_iff ha hex c
    (fun i k hk ↦ hf i k (hk.trans_le (le_max_right _ _)))
    (fun i k hk ↦ hd i k (hk.trans_le (le_max_right _ _)))).mp h
  refine hasDiagonalIndex_iff.mpr ⟨n, _, ?_, he⟩
  rw [hasDiagonalRank_iff_finrank, ← intersectionStep_def F (fun _ ↦ -(n : ℤ)),
    ← filtrationDiagonal_def F (fun _ ↦ -(n : ℤ))]
  exact ⟨hs, hfin, rfl⟩

end Field

end Submodule
