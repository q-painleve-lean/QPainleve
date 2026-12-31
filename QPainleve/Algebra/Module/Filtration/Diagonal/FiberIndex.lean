/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Weighted
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Index
import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import TauCeti.RingTheory.Flat.Pi
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-! # The index of a family on field-valued points -/

public section

open LinearMap Module

namespace Submodule.HasDiagonalRank

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    {F : ι → ℤ → Submodule R M} {c : ι → ℤ} {r : ℕ}

attribute [local instance] Submodule.extendedGroup

/-- Finiteness of both defects and the index at a new cut on every
field-valued point. Only the grades between the two cuts and flat
principal parts at their common lower bound are required. -/
theorem finite_and_index_filtrationDiagonal_baseChange
    (H : HasDiagonalRank (fun i ↦ F i (c i)) r) (a : ι → ℤ)
    (ha : ∀ i, AntitoneOn (F i) (Set.Icc (min (a i) (c i)) (max (a i) (c i))))
    (hfl : ∀ i, Module.Flat R (M ⧸ F i (min (a i) (c i))))
    (hf : ∀ i, ∀ j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)),
      Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)),
      Projective R ((F i j).Subquotient (F i (j + 1))))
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
  let l := a ⊓ c
  have hc : l ≤ c := inf_le_right
  have hl : l ≤ a := inf_le_left
  have hm (i) (j : ℤ) (hj : j ∈ Set.Ico (l i) (c i)) :
      j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)) :=
    ⟨hj.1, hj.2.trans_le (le_max_right _ _)⟩
  have hstep (i) (j : ℤ) (hj : j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i))) :
      F i (j + 1) ≤ F i j :=
    ha i ⟨hj.1, hj.2.le⟩ ⟨hj.1.trans (by omega), Int.add_one_le_iff.mpr hj.2⟩ (by omega)
  have ht := H.of_le (fun i j hj hj' ↦ hstep i j (hm i j ⟨hj, hj'⟩)) hc
    (fun i j hj ↦ hf i j (hm i j hj)) (fun i j hj ↦ hp i j (hm i j hj)) d
    (fun i j hj ↦ hd i j (hm i j hj))
  have hs := ht.baseChange K
  rw [hasDiagonalRank_iff_finrank] at hs
  have hu (i) : Set.Ico (l i) (a i) ⊆ Set.Ico (min (a i) (c i)) (max (a i) (c i)) :=
    Set.Ico_subset_Ico le_rfl (le_max_left _ _)
  have hstep' (i) (j : ℤ) (hj : l i ≤ j) (hj' : j < a i) :=
    hstep i j (hu i ⟨hj, hj'⟩)
  have hle (i) : F i (a i) ≤ F i (l i) := filtrationInterval_le_of_steps (hstep' i) (hl i)
  have hg (i) :
      Module.Finite K ((G i (l i)).Subquotient (G i (a i))) ∧
        finrank K ((G i (l i)).Subquotient (G i (a i))) =
          ∑ j : Set.Ico (l i) (a i), d i j := by
    have := finite_filtrationInterval (R := R) (hstep' i) (hl i)
      (fun j hj hj' ↦ hf i j (hu i ⟨hj, hj'⟩))
    have hflat (j) (hj : j ∈ Set.Ico (l i) (a i)) :
        Module.Flat R ((F i j).Subquotient (F i (j + 1))) := by
      have := hp i j (hu i hj)
      infer_instance
    have := flat_filtrationInterval (R := R) (hstep' i) (hl i)
      (fun j hj hj' ↦ hflat j ⟨hj, hj'⟩)
    have hi : (F i (l i)).subtype.IsPure :=
      isPure_subtype_restrictScalars_of_flat_quotient (R := R) (F i (l i))
    let E := baseChangeSubquotientEquiv (hi.lTensor_injective K) (Or.inl (hle i))
    refine ⟨Module.Finite.equiv E, E.finrank_eq.symm.trans
      (TauCeti.Module.finrank_tensorProduct_eq_of_rankAtStalk_eq ?_)⟩
    funext p
    rw [rankAtStalk_filtrationInterval_eq_sum (hstep' i)
      (fun j hj ↦ hf i j (hu i hj)) hflat (hl i) p, Pi.natCast_apply]
    exact Finset.sum_congr rfl fun j _ ↦ hd i j (hu i j.property) p
  let P i := G i (l i)
  let Q i := G i (a i)
  have hqp : Q ≤ P := fun i ↦ baseChange_mono K (hle i)
  have hsurj : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ) := hs.1
  have hr : finrank K ↥(⨅ i, P i) = r + ∑ i, ∑ j : Set.Ico (l i) (c i), d i j := hs.2.2
  have htq (i) : Module.Finite K ((P i).Subquotient (Q i)) := (hg i).1
  have hq : Module.Finite K ((∀ i, TensorProduct R K M ⧸ P i) ⧸
      LinearMap.range (LinearMap.pi fun i ↦ (P i).mkQ)) := by
    rw [range_eq_top.mpr hsurj]
    infer_instance
  rw [intersectionStep_def, filtrationDiagonal_def]
  have hfin : Module.Finite K ↥(⨅ i, P i) := hs.2.1
  refine ⟨Submodule.finiteDimensional_of_le (iInf_mono hqp),
    Subquotient.finite_cokernel_pi_mkQ P Q hqp hq, ?_⟩
  rw [Subquotient.index_pi_mkQ_of_le P Q hqp hfin hq, index_of_surjective hsurj,
    ker_pi, iInf_congr fun i ↦ ker_mkQ (P i), hr, Nat.cast_add, ← Nat.cast_sum]
  exact congrArg (fun n : ℕ ↦ (r : ℤ) +
    ↑(∑ i, ∑ j : Set.Ico (l i) (c i), d i j) - n)
      (Finset.sum_congr rfl fun i _ ↦ (hg i).2)

end Submodule.HasDiagonalRank
