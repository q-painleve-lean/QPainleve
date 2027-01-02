/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Rank
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Index
public import Mathlib.LinearAlgebra.Dual.Defs
import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import TauCeti.RingTheory.Flat.Pi
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
import QPainleve.Algebra.BigOperators.Finset.Int

/-! # The index of a family on field-valued points -/

public section

open LinearMap Module

namespace Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    {F : ι → ℤ → Submodule R M} {c : ι → ℤ}

attribute [local instance] Submodule.extendedGroup

/-- At a surjective reference cut with finite flat kernel, the fieldwise index
uses the stalk ranks of the kernel and the intervening grades at the given point.
Only the common lower intersection and the lower steps on strictly tightened
rows need to stay embedded after tensoring. -/
theorem finite_and_index_filtrationDiagonal_baseChange_of_injective
    (hs : Function.Surjective (filtrationDiagonal F c))
    (hc₀ : Module.Finite R (intersectionStep F c))
    (hp₀ : Module.Flat R (intersectionStep F c)) (a : ι → ℤ)
    (ha : ∀ i, AntitoneOn (F i) (Set.Icc (min (a i) (c i)) (max (a i) (c i))))
    (hf : ∀ i, ∀ j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)),
      Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)),
      Module.Flat R ((F i j).Subquotient (F i (j + 1))))
    (K : Type*) [Field K] [Algebra R K]
    (hi : Function.Injective ((⨅ i, F i (min (a i) (c i))).subtype.lTensor K))
    (ht : ∀ i, c i < a i → Function.Injective ((F i (c i)).subtype.lTensor K)) :
    let p := PrimeSpectrum.comap (algebraMap R K) ⟨⊥, Ideal.isPrime_bot⟩
    let d i j := rankAtStalk ((F i j).Subquotient (F i (j + 1))) p
    let G i j := (F i j).baseChange K
    Module.Finite K (intersectionStep G a) ∧
      Module.Finite K ((∀ i, TensorProduct R K M ⧸ G i (a i)) ⧸
        LinearMap.range (filtrationDiagonal G a)) ∧
      (filtrationDiagonal G a).index = (rankAtStalk (intersectionStep F c) p : ℤ) +
        ↑(∑ i, ∑ j : Set.Ico (min (a i) (c i)) (c i), d i j) -
        ↑(∑ i, ∑ j : Set.Ico (min (a i) (c i)) (a i), d i j) := by
  intro p d G
  let l := a ⊓ c
  have hc : l ≤ c := inf_le_right
  have hl : l ≤ a := inf_le_left
  have hm (i) (j : ℤ) (hj : j ∈ Set.Ico (l i) (c i)) :
      j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)) :=
    ⟨hj.1, hj.2.trans_le (le_max_right _ _)⟩
  have hstep (i) (j : ℤ) (hj : j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i))) :
      F i (j + 1) ≤ F i j :=
    ha i ⟨hj.1, hj.2.le⟩ ⟨hj.1.trans (by omega), Int.add_one_le_iff.mpr hj.2⟩ (by omega)
  have hm' (i) (j : ℤ) (hj : l i ≤ j) (hj' : j < c i) := hstep i j (hm i j ⟨hj, hj'⟩)
  have hf₀ := finite_intersectionStep_of_surjective hm' hc hs hc₀
    (fun i j hj ↦ hf i j (hm i j hj))
  have hp₁ := flat_intersectionStep_of_surjective hm' hc hs hp₀
    (fun i j hj ↦ hp i j (hm i j hj))
  have hr₀ := rankAtStalk_intersectionStep_eq_sum hm' hc hs hc₀ hp₀
    (fun i j hj ↦ hf i j (hm i j hj))
    (fun i j hj ↦ hp i j (hm i j hj)) p
  rw [intersectionStep_def F l] at hr₀
  rw [intersectionStep_def] at hf₀ hp₁
  rw [filtrationDiagonal_def] at hs
  let L i := F i (l i)
  have hs₀ := Subquotient.surjective_pi_mkQ_of_le L (fun i ↦ F i (c i))
    (fun i ↦ filtrationInterval_le_of_steps (hm' i) (hc i)) hs
  let E₀ := iInfEquivOfEq K (baseChange_iInf_of_surjective_pi_mkQ K L hs₀) hi
  have hu (i) : Set.Ico (l i) (a i) ⊆ Set.Ico (min (a i) (c i)) (max (a i) (c i)) :=
    Set.Ico_subset_Ico le_rfl (le_max_left _ _)
  have hstep' (i) (j : ℤ) (hj : l i ≤ j) (hj' : j < a i) :=
    hstep i j (hu i ⟨hj, hj'⟩)
  have hle (i) : F i (a i) ≤ F i (l i) := filtrationInterval_le_of_steps (hstep' i) (hl i)
  have hg (i) :
      Module.Finite K ((G i (l i)).Subquotient (G i (a i))) ∧
        finrank K ((G i (l i)).Subquotient (G i (a i))) =
          ∑ j : Set.Ico (l i) (a i), d i j := by
    by_cases h : c i < a i
    · have hli : l i = c i := min_eq_right h.le
      have hi' : Function.Injective ((F i (l i)).subtype.lTensor K) := by
        rw [hli]
        exact ht i h
      have := finite_filtrationInterval (R := R) (hstep' i) (hl i)
        (fun j hj hj' ↦ hf i j (hu i ⟨hj, hj'⟩))
      have hflat (j) (hj : j ∈ Set.Ico (l i) (a i)) := hp i j (hu i hj)
      have := flat_filtrationInterval (R := R) (hstep' i) (hl i)
        (fun j hj hj' ↦ hflat j ⟨hj, hj'⟩)
      let E := baseChangeSubquotientEquiv hi' (Or.inl (hle i))
      refine ⟨Module.Finite.equiv E, E.finrank_eq.symm.trans ?_⟩
      have he := rankAtStalk_baseChange (R := R) (M := (F i (l i)).Subquotient (F i (a i)))
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
      rw [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply] at he
      exact he.trans (rankAtStalk_filtrationInterval_eq_sum (hstep' i)
        (fun j hj ↦ hf i j (hu i hj)) hflat (hl i) p)
    · rw [show l i = a i from min_eq_left (le_of_not_gt h)]
      have : Subsingleton ((G i (a i)).Subquotient (G i (a i))) :=
        Subquotient.subsingleton_iff.mpr le_rfl
      exact ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩
  let P i := G i (l i)
  let Q i := G i (a i)
  have hqp : Q ≤ P := fun i ↦ baseChange_mono K (hle i)
  have hsurj : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ) :=
    surjective_pi_mkQ_baseChange K L hs₀
  have hr : finrank K ↥(⨅ i, P i) =
      rankAtStalk (intersectionStep F c) p + ∑ i, ∑ j : Set.Ico (l i) (c i), d i j := by
    have he := rankAtStalk_baseChange (R := R) (M := ↥(⨅ i, L i))
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
    rw [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply] at he
    exact E₀.finrank_eq.symm.trans (he.trans hr₀)
  have htq (i) : Module.Finite K ((P i).Subquotient (Q i)) := (hg i).1
  have hq : Module.Finite K ((∀ i, TensorProduct R K M ⧸ P i) ⧸
      LinearMap.range (LinearMap.pi fun i ↦ (P i).mkQ)) := by
    rw [range_eq_top.mpr hsurj]
    infer_instance
  rw [intersectionStep_def, filtrationDiagonal_def]
  have hfin : Module.Finite K ↥(⨅ i, P i) := Module.Finite.equiv E₀
  refine ⟨Submodule.finiteDimensional_of_le (iInf_mono hqp),
    Subquotient.finite_cokernel_pi_mkQ P Q hqp hq, ?_⟩
  rw [Subquotient.index_pi_mkQ_of_le P Q hqp hfin hq, index_of_surjective hsurj,
    ker_pi, iInf_congr fun i ↦ ker_mkQ (P i), hr, Nat.cast_add, ← Nat.cast_sum]
  exact congrArg (fun n : ℕ ↦ (rankAtStalk (intersectionStep F c) p : ℤ) +
    ↑(∑ i, ∑ j : Set.Ico (l i) (c i), d i j) - n)
      (Finset.sum_congr rfl fun i _ ↦ (hg i).2)

/-- At a surjective reference cut with finite flat kernel and flat principal
parts at the common lower bound, the fieldwise index uses the stalk ranks of
the kernel and the intervening grades at the given point. -/
theorem finite_and_index_filtrationDiagonal_baseChange
    (hs : Function.Surjective (filtrationDiagonal F c))
    (hc₀ : Module.Finite R (intersectionStep F c))
    (hp₀ : Module.Flat R (intersectionStep F c)) (a : ι → ℤ)
    (ha : ∀ i, AntitoneOn (F i) (Set.Icc (min (a i) (c i)) (max (a i) (c i))))
    (hfl : ∀ i, Module.Flat R (M ⧸ F i (min (a i) (c i))))
    (hf : ∀ i, ∀ j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)),
      Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)),
      Module.Flat R ((F i j).Subquotient (F i (j + 1))))
    (K : Type*) [Field K] [Algebra R K] :
    let p := PrimeSpectrum.comap (algebraMap R K) ⟨⊥, Ideal.isPrime_bot⟩
    let d i j := rankAtStalk ((F i j).Subquotient (F i (j + 1))) p
    let G i j := (F i j).baseChange K
    Module.Finite K (intersectionStep G a) ∧
      Module.Finite K ((∀ i, TensorProduct R K M ⧸ G i (a i)) ⧸
        LinearMap.range (filtrationDiagonal G a)) ∧
      (filtrationDiagonal G a).index = (rankAtStalk (intersectionStep F c) p : ℤ) +
        ↑(∑ i, ∑ j : Set.Ico (min (a i) (c i)) (c i), d i j) -
        ↑(∑ i, ∑ j : Set.Ico (min (a i) (c i)) (a i), d i j) := by
  have hs' := Subquotient.surjective_pi_mkQ_of_le (fun i ↦ F i (min (a i) (c i)))
    (fun i ↦ F i (c i)) (fun i ↦ ha i
      ⟨le_rfl, min_le_max⟩ ⟨min_le_right _ _, le_max_right _ _⟩ (min_le_right _ _))
    (by rw [← filtrationDiagonal_def F]; exact hs)
  have hi := (isPure_iInf_of_surjective_pi_mkQ hs').lTensor_injective K
  have ht (i) (h : c i < a i) : Function.Injective ((F i (c i)).subtype.lTensor K) := by
    have hq := hfl i
    rw [min_eq_right h.le] at hq
    exact (isPure_subtype_restrictScalars_of_flat_quotient (R := R)
      (F i (c i))).lTensor_injective K
  exact finite_and_index_filtrationDiagonal_baseChange_of_injective
    hs hc₀ hp₀ a ha hf hp K hi ht

/-- Sum the grade ranks over a prefix of each interval. The prescribed
ranks only have to agree at the point where the index is computed. -/
theorem sum_rankAtStalk_grade_eq {a b : ι → ℤ} (hb : b ≤ a ⊔ c) (p : PrimeSpectrum R)
    {d : ι → ℤ → ℕ} (hd : ∀ i, ∀ j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)),
      rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i j) :
    (∑ i, ∑ j : Set.Ico (min (a i) (c i)) (b i),
      rankAtStalk ((F i j).Subquotient (F i (j + 1))) p) =
    ∑ i, ∑ j : Set.Ico (min (a i) (c i)) (b i), d i j :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    hd i j ⟨j.property.1, j.property.2.trans_le (hb i)⟩

/-- For a reference diagonal of rank `r` and constant grade ranks, the same
integer computes the index at every field-valued point. Flat principal parts
at the common lower bound supply the required tensor injectivity. -/
theorem HasDiagonalRank.finite_and_index_filtrationDiagonal_baseChange {r : ℕ}
    (H : HasDiagonalRank (fun i ↦ F i (c i)) r) (a : ι → ℤ)
    (ha : ∀ i, AntitoneOn (F i) (Set.Icc (min (a i) (c i)) (max (a i) (c i))))
    (hfl : ∀ i, Module.Flat R (M ⧸ F i (min (a i) (c i))))
    (hf : ∀ i, ∀ j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)),
      Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)),
      Module.Flat R ((F i j).Subquotient (F i (j + 1))))
    {d : ι → ℤ → ℕ} (hd : ∀ i, ∀ j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)),
      ∀ p : PrimeSpectrum R, rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i j)
    (K : Type*) [Field K] [Algebra R K] :
    let G i j := (F i j).baseChange K
    Module.Finite K (intersectionStep G a) ∧
      Module.Finite K ((∀ i, TensorProduct R K M ⧸ G i (a i)) ⧸
        LinearMap.range (filtrationDiagonal G a)) ∧
      (filtrationDiagonal G a).index = (r : ℤ) +
        ↑(∑ i, ∑ j : Set.Ico (min (a i) (c i)) (c i), d i j) -
        ↑(∑ i, ∑ j : Set.Ico (min (a i) (c i)) (a i), d i j) := by
  intro G
  rw [hasDiagonalRank_iff, ← intersectionStep_def F c, ← filtrationDiagonal_def F c] at H
  obtain ⟨hs₀, hc₀, hp₀, hr⟩ := H
  obtain ⟨hk, hq, he⟩ := Submodule.finite_and_index_filtrationDiagonal_baseChange
    hs₀ hc₀ inferInstance a ha hfl hf hp K
  refine ⟨hk, hq, he.trans ?_⟩
  rw [hr, sum_rankAtStalk_grade_eq (a := a) (c := c) le_sup_right _
    (fun i j hj ↦ hd i j hj _), sum_rankAtStalk_grade_eq (a := a) (c := c) le_sup_left _
    (fun i j hj ↦ hd i j hj _)]

/-- For a family of filtrations with lattice shifts along primitive vectors,
the fieldwise index at any cut is determined by the stalk ranks of the
reference intersection and the initial grades at the image of the field point. -/
theorem finite_and_index_filtrationDiagonal_baseChange_of_lattice_shifts
    {N : Type*} [AddCommGroup N] {v : ι → N}
    (ha : ∀ i, Antitone (F i))
    (hx : ∀ i, ⨆ j, F i j = ⊤)
    (ht : ∀ i (m : Dual ℤ N), ∃ T : M ≃ₗ[R] M,
      ∀ n, (F i n).map T.toLinearMap = F i (n + m (v i)))
    (hu : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (hf : ∀ i, Module.Finite R ((F i 0).Subquotient (F i 1)))
    (hp : ∀ i, Module.Flat R ((F i 0).Subquotient (F i 1)))
    (hs : Function.Surjective (filtrationDiagonal F c))
    (hf₀ : Module.Finite R (intersectionStep F c))
    (hp₀ : Module.Flat R (intersectionStep F c))
    (a : ι → ℤ) (K : Type*) [Field K] [Algebra R K] :
    let p := PrimeSpectrum.comap (algebraMap R K) ⟨⊥, Ideal.isPrime_bot⟩
    let G i j := (F i j).baseChange K
    Module.Finite K (intersectionStep G a) ∧
      Module.Finite K ((∀ i, TensorProduct R K M ⧸ G i (a i)) ⧸
        LinearMap.range (filtrationDiagonal G a)) ∧
      (filtrationDiagonal G a).index = (rankAtStalk (intersectionStep F c) p : ℤ) -
        ∑ i, (a i - c i) * (rankAtStalk ((F i 0).Subquotient (F i 1)) p : ℤ) := by
  intro p G
  obtain ⟨hk, hq, hidx⟩ := Submodule.finite_and_index_filtrationDiagonal_baseChange
    hs hf₀ hp₀ a (fun i ↦ (ha i).antitoneOn _)
    (fun i ↦ flat_quotient_of_lattice_shifts (ha i) (hx i) (ht i) (hu i))
    (fun i j _ ↦ finite_grade_of_lattice_shifts (ht i) (hu i) j)
    (fun i j _ ↦ by
      obtain ⟨E⟩ := nonempty_gradeEquiv_of_lattice_shifts (F := F i) (ht i) (hu i) j
      exact Module.Flat.of_linearEquiv E.symm) K
  refine ⟨hk, hq, hidx.trans ?_⟩
  let m i := rankAtStalk ((F i 0).Subquotient (F i 1)) p
  have hw (i) (j : ℤ) (_ : j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i))) :
      rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = m i := by
    rw [rankAtStalk_grade_of_lattice_shifts (F := F i) (ht i) (hu i) j]
  rw [sum_rankAtStalk_grade_eq (d := fun i _ ↦ m i) (a := a) (c := c) le_sup_right p hw,
    sum_rankAtStalk_grade_eq (d := fun i _ ↦ m i) (a := a) (c := c) le_sup_left p hw,
    Finset.interval_index_min (d := m) (c := c) (add_sub_cancel_right _ _).symm]
  simp only [m, p, sub_mul, Finset.sum_sub_distrib]
  omega

end Submodule
