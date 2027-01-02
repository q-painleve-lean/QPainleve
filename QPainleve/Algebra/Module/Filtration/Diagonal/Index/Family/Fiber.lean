/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Index.Family
public import QPainleve.Algebra.Module.Filtration.Diagonal.Index.Fiber
import QPainleve.Algebra.Module.Filtration.Diagonal.Weighted
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
import QPainleve.Algebra.BigOperators.Finset.Int
import TauCeti.RingTheory.Flat.Pi
import QPainleve.RingTheory.Spectrum.Prime.RingHom

/-!
# Detecting the diagonal index of an affine family on its fibres

An index witness consists of a uniform bound and the rank of the kernel
at that bound. The index at a field-valued point may be measured at any
other cut, including one where the diagonal is not surjective.
-/

public section

open Module

namespace Submodule

universe u

variable {ι : Type*} [Fintype ι] {R : Type u} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M]
    {F : ι → ℤ → Submodule R M} {d : ι → ℕ} {e : ℤ}

attribute [local instance] Submodule.extendedGroup

variable (ha : ∀ i, Antitone (F i)) (hx : ∀ i, ⨆ j, F i j = ⊤)
    (hg : ∀ i j, Module.Finite R ((F i j).Subquotient (F i (j + 1))) ∧
      Projective R ((F i j).Subquotient (F i (j + 1))) ∧
      ∀ p : PrimeSpectrum R, rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i)

include ha hx hg in
/-- The diagonal at a single field-valued point detects the corrected
kernel rank at any surjective reference cut. -/
theorem finite_and_index_filtrationDiagonal_baseChange_of_grade_rank
    {c : ι → ℤ} (hs : Function.Surjective (filtrationDiagonal F c))
    (hf : Module.Finite R (intersectionStep F c))
    (hp : Module.Flat R (intersectionStep F c)) (a : ι → ℤ)
    (K : Type*) [Field K] [Algebra R K] :
    let G i j := (F i j).baseChange K
    let x := PrimeSpectrum.comap (algebraMap R K) ⟨⊥, Ideal.isPrime_bot⟩
    Module.Finite K (intersectionStep G a) ∧
      Module.Finite K ((∀ i, TensorProduct R K M ⧸ G i (a i)) ⧸
        LinearMap.range (filtrationDiagonal G a)) ∧
      (filtrationDiagonal G a).index = (rankAtStalk (intersectionStep F c) x : ℤ) +
        ∑ i, c i * (d i : ℤ) - ∑ i, a i * (d i : ℤ) := by
  intro G x
  have hfl i j : Module.Flat R ((F i j).Subquotient (F i (j + 1))) := by
    have := (hg i j).2.1
    infer_instance
  obtain ⟨hk, hq, hi⟩ := finite_and_index_filtrationDiagonal_baseChange hs hf hp a
    (fun i ↦ (ha i).antitoneOn _)
    (fun i ↦ flat_quotient_of_flat_grades (ha i) (hx i) (fun j _ ↦ hfl i j))
    (fun i j _ ↦ (hg i j).1) (fun i j _ ↦ hfl i j) K
  refine ⟨hk, hq, hi.trans ?_⟩
  have hd i j := (hg i j).2.2
  simpa only [hd] using Finset.interval_index_min (d := d) (c := c)
    (add_sub_cancel_right (rankAtStalk (intersectionStep F c) x : ℤ) _).symm a

include ha hx hg

/-- All field-valued fibres have finite defects at every cut. A step
in one row subtracts its grade rank from the index. -/
theorem HasDiagonalIndex.finite_and_index (H : HasDiagonalIndex F d e)
    (a : ι → ℤ) (K : Type*) [Field K] [Algebra R K] :
    let G i j := (F i j).baseChange K
    Module.Finite K (intersectionStep G a) ∧
      Module.Finite K ((∀ i, TensorProduct R K M ⧸ G i (a i)) ⧸
        LinearMap.range (filtrationDiagonal G a)) ∧
      (filtrationDiagonal G a).index = e - ∑ i, a i * (d i : ℤ) := by
  obtain ⟨n, r, hr, he⟩ := hasDiagonalIndex_iff.mp H
  let c := fun _ : ι ↦ -(n : ℤ)
  have hs : Function.Surjective (filtrationDiagonal F c) := by
    rw [filtrationDiagonal_def]
    exact hr.surjective
  have hf : Module.Finite R (intersectionStep F c) := by
    rw [intersectionStep_def]
    exact hr.finite
  have hp : Projective R (intersectionStep F c) := by
    rw [intersectionStep_def]
    exact hr.projective
  obtain ⟨hk, hq, hi⟩ := finite_and_index_filtrationDiagonal_baseChange_of_grade_rank
    ha hx hg hs hf inferInstance a K
  refine ⟨hk, hq, hi.trans ?_⟩
  rw [intersectionStep_def]
  simp only [c, hr.rank, he, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum,
    add_neg_cancel_right]

/-- Recover a uniform affine witness from a single cut on field-valued
fibres. The numerical condition accounts for the empty spectrum, where
there may be no nonnegative candidate rank for a negative index. -/
theorem hasDiagonalIndex_iff_forall_index_baseChange
    {c : ι → ℤ} (hs : Function.Surjective (filtrationDiagonal F c))
    (hf : Module.Finite R (intersectionStep F c))
    (hp : Projective R (intersectionStep F c)) (a : ι → ℤ) :
    HasDiagonalIndex F d e ↔ (Subsingleton R → ∃ n : ℕ, 0 ≤ e + n * ∑ i, (d i : ℤ)) ∧
      ∀ (K : Type u) [Field K] [Algebra R K],
        (filtrationDiagonal (fun i j ↦ (F i j).baseChange K) a).index =
          e - ∑ i, a i * (d i : ℤ) := by
  constructor
  · intro H
    refine ⟨?_, fun K _ _ ↦ (H.finite_and_index ha hx hg a K).2.2⟩
    intro h
    exact hasDiagonalIndex_iff_of_subsingleton.mp H
  rintro ⟨hn, hi⟩
  cases subsingleton_or_nontrivial R with
  | inl _ => exact hasDiagonalIndex_iff_of_subsingleton.mpr (hn inferInstance)
  | inr _ =>
    have H : ∀ x : PrimeSpectrum R,
        (rankAtStalk (intersectionStep F c) x : ℤ) = e - ∑ i, c i * (d i : ℤ) := by
      rw [PrimeSpectrum.forall_iff_forall_comap_bot]
      intro K _ _
      have h := (finite_and_index_filtrationDiagonal_baseChange_of_grade_rank
        ha hx hg hs hf inferInstance a K).2.2
      rw [hi, sub_left_inj] at h
      exact eq_sub_iff_add_eq.mpr h.symm
    obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
    have hr : HasDiagonalRank (fun i ↦ F i (c i)) (rankAtStalk (intersectionStep F c) x) := by
      rw [hasDiagonalRank_iff, ← filtrationDiagonal_def F c, ← intersectionStep_def F c]
      exact ⟨hs, hf, hp, fun y ↦ by exact_mod_cast (H y).trans (H x).symm⟩
    obtain ⟨n, h⟩ := hr.eventually_weighted ha (fun i j _ ↦ (hg i j).1)
      (fun i j _ ↦ (hg i j).2.1) (fun i j _ ↦ (hg i j).2.2) (fun _ ↦ 0) (fun _ ↦ 1)
      (by simp) (H x)
    refine hasDiagonalIndex_iff.mpr ⟨n, ?_⟩
    simpa using (h n le_rfl).2

end Submodule
