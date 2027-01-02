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

/-- All field-valued fibres have finite defects at every cut, and a step in one
row subtracts its grade rank at the chosen point from the index. For an explicit
witness cut `c`, `HasDiagonalRank.finite_and_index_filtrationDiagonal_baseChange_of_grade_rank`
requires hypotheses only on the intervening interval `Ico (min (a i) (c i)) (max (a i) (c i))`. -/
theorem HasDiagonalIndex.finite_and_index_filtrationDiagonal_baseChange
    (H : HasDiagonalIndex F d e) (a : ι → ℤ)
    (ha : ∀ i, AntitoneOn (F i) (Set.Iic (max (a i) 0)))
    (hfl : ∀ i, ∀ j ≤ min (a i) 0, Module.Flat R (M ⧸ F i j))
    (hf : ∀ i, ∀ j < max (a i) 0,
      Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j < max (a i) 0,
      Module.Flat R ((F i j).Subquotient (F i (j + 1))))
    (K : Type*) [Field K] [Algebra R K]
    (hd : ∀ i, ∀ j < max (a i) 0,
      rankAtStalk ((F i j).Subquotient (F i (j + 1)))
        (PrimeSpectrum.comap (algebraMap R K) ⟨⊥, Ideal.isPrime_bot⟩) = d i) :
    let G i j := (F i j).baseChange K
    Module.Finite K (intersectionStep G a) ∧
      Module.Finite K ((∀ i, TensorProduct R K M ⧸ G i (a i)) ⧸
        LinearMap.range (filtrationDiagonal G a)) ∧
      (filtrationDiagonal G a).index = e - ∑ i, a i * (d i : ℤ) := by
  obtain ⟨n, r, hr, he⟩ := hasDiagonalIndex_iff.mp H
  let c : ι → ℤ := fun _ ↦ -(n : ℤ)
  have hc₀ (i : ι) : c i ≤ 0 := Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)
  have he' : (r : ℤ) = e - ∑ i, c i * (d i : ℤ) := by
    simpa only [c, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, sub_neg_eq_add] using he
  exact hr.finite_and_index_filtrationDiagonal_baseChange_of_grade_rank he' a
    (fun i ↦ (ha i).mono fun _ hj ↦ hj.2.trans (max_le_max_left _ (hc₀ i)))
    (fun i ↦ hfl i _ (min_le_min_left _ (hc₀ i)))
    (fun i j hj ↦ hf i j (hj.2.trans_le (max_le_max_left _ (hc₀ i))))
    (fun i j hj ↦ hp i j (hj.2.trans_le (max_le_max_left _ (hc₀ i)))) K
    (fun i j hj ↦ hd i j (hj.2.trans_le (max_le_max_left _ (hc₀ i))))

/-- Recover a uniform affine witness from a single cut on field-valued
fibres. The numerical condition accounts for the empty spectrum, where
there may be no nonnegative candidate rank for a negative index. Projectivity
is needed only for grades strictly below the reference cut. -/
theorem hasDiagonalIndex_iff_forall_index_baseChange
    (ha : ∀ i, Antitone (F i)) (hx : ∀ i, ⨆ j, F i j = ⊤)
    {c : ι → ℤ} (hs : Function.Surjective (filtrationDiagonal F c))
    (hf : Module.Finite R (intersectionStep F c))
    (hp : Projective R (intersectionStep F c)) (a : ι → ℤ)
    (hg : ∀ i, ∀ j < max (max (a i) (c i)) 0,
      Module.Finite R ((F i j).Subquotient (F i (j + 1))) ∧
      Module.Flat R ((F i j).Subquotient (F i (j + 1))) ∧
      ∀ p : PrimeSpectrum R, rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i)
    (hproj : ∀ i, ∀ j < c i, Projective R ((F i j).Subquotient (F i (j + 1)))) :
    HasDiagonalIndex F d e ↔ (Subsingleton R → ∃ n : ℕ, 0 ≤ e + n * ∑ i, (d i : ℤ)) ∧
      ∀ (K : Type u) [Field K] [Algebra R K],
        (filtrationDiagonal (fun i j ↦ (F i j).baseChange K) a).index =
          e - ∑ i, a i * (d i : ℤ) := by
  constructor
  · intro H
    refine ⟨fun _ ↦ hasDiagonalIndex_iff_of_subsingleton.mp H, fun K _ _ ↦ ?_⟩
    exact (H.finite_and_index_filtrationDiagonal_baseChange a
      (fun i ↦ (ha i).antitoneOn _)
      (fun i j hj ↦ flat_quotient_of_flat_grades (ha i) (hx i)
        (fun k hk ↦ (hg i k (hk.trans_le
          (hj.trans ((min_le_right _ _).trans (le_max_right _ _))))).2.1))
      (fun i j hj ↦ (hg i j (hj.trans_le (max_le_max_right _ (le_max_left _ _)))).1)
      (fun i j hj ↦ (hg i j (hj.trans_le (max_le_max_right _ (le_max_left _ _)))).2.1) K
      (fun i j hj ↦ (hg i j (hj.trans_le (max_le_max_right _ (le_max_left _ _)))).2.2 _)).2.2
  rintro ⟨hn, hi⟩
  cases subsingleton_or_nontrivial R with
  | inl _ => exact hasDiagonalIndex_iff_of_subsingleton.mpr (hn inferInstance)
  | inr _ =>
    have H : ∀ x : PrimeSpectrum R,
        (rankAtStalk (intersectionStep F c) x : ℤ) = e - ∑ i, c i * (d i : ℤ) := by
      rw [PrimeSpectrum.forall_iff_forall_comap_bot]
      intro K _ _
      have h := (finite_and_index_filtrationDiagonal_baseChange_of_grade_rank_of_iSup_eq_top
        ha hx hs hf inferInstance a
        (fun i j hj ↦ (hg i j (hj.trans_le (min_le_max.trans (le_max_left _ _)))).2.1)
        (fun i j hj ↦ (hg i j (hj.2.trans_le (le_max_left _ _))).1)
        (fun i j hj ↦ (hg i j (hj.2.trans_le (le_max_left _ _))).2.1) K
        (fun i j hj ↦ (hg i j (hj.2.trans_le (le_max_left _ _))).2.2 _)).2.2
      rw [hi, sub_left_inj] at h
      exact eq_sub_iff_add_eq.mpr h.symm
    obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
    have hr : HasDiagonalRank (fun i ↦ F i (c i)) (rankAtStalk (intersectionStep F c) x) := by
      rw [hasDiagonalRank_iff, ← filtrationDiagonal_def F c, ← intersectionStep_def F c]
      exact ⟨hs, hf, hp, fun y ↦ by exact_mod_cast (H y).trans (H x).symm⟩
    have hc (i : ι) (j : ℤ) (hj : j < c i) : j < max (max (a i) (c i)) 0 :=
      hj.trans_le ((le_max_right _ _).trans (le_max_left _ _))
    obtain ⟨n, h⟩ := hr.eventually_weighted ha (fun i j hj ↦ (hg i j (hc i j hj)).1)
      hproj (fun i j hj ↦ (hg i j (hc i j hj)).2.2)
      (fun _ ↦ 0) (fun _ ↦ 1) (by simp) (H x)
    refine hasDiagonalIndex_iff.mpr ⟨n, ?_⟩
    simpa using (h n le_rfl).2

end Submodule
