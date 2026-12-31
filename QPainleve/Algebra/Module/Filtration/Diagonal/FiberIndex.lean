/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Weighted
public import QPainleve.Algebra.Module.Filtration.Diagonal.Index
import QPainleve.RingTheory.Pure.Subquotient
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
    (H : HasDiagonalRank (fun i ↦ F i (c i)) r) (ha : ∀ i, Antitone (F i))
    (a : ι → ℤ) (hfl : ∀ i, Module.Flat R (M ⧸ F i (min (a i) (c i))))
    (hf : ∀ i, ∀ j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)),
      Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)),
      Projective R ((F i j).Subquotient (F i (j + 1))))
    {d : ι → ℕ} (hd : ∀ i, ∀ j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)),
      ∀ p : PrimeSpectrum R, rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i)
    {e : ℤ} (he : (r : ℤ) = e - ∑ i, c i * (d i : ℤ)) (K : Type*) [Field K] [Algebra R K] :
    let G i j := (F i j).baseChange K
    Module.Finite K (intersectionStep G a) ∧
      Module.Finite K ((∀ i, TensorProduct R K M ⧸ G i (a i)) ⧸
        LinearMap.range (filtrationDiagonal G a)) ∧
      (filtrationDiagonal G a).index = e - ∑ i, a i * (d i : ℤ) := by
  intro G
  let l := a ⊓ c
  have hc : l ≤ c := inf_le_right
  have hl : l ≤ a := inf_le_left
  have hm (i) (j : ℤ) (hj : j ∈ Set.Ico (l i) (c i)) :
      j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)) :=
    ⟨hj.1, hj.2.trans_le (le_max_right _ _)⟩
  obtain ⟨t, ht, hte⟩ := H.lower_index (fun i j _ _ ↦ ha i (by omega)) hc
    (fun i j hj ↦ hf i j (hm i j hj)) (fun i j hj ↦ hp i j (hm i j hj)) d
    (fun i j hj ↦ hd i j (hm i j hj)) he
  have hs := ht.baseChange K
  rw [hasDiagonalRank_iff_finrank] at hs
  have hg (i) (j : ℤ) (hj : j ∈ Finset.Ico (l i) (a i)) :
      Module.Finite K ((G i j).Subquotient (G i (j + 1))) ∧
        finrank K ((G i j).Subquotient (G i (j + 1))) = d i := by
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
    have hu : j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)) :=
      ⟨hj₁, hj₂.trans_le (le_max_left _ _)⟩
    have := hf i j hu
    have := hp i j hu
    have := flat_filtrationInterval (F := F i) (R := R)
      (fun _ _ _ ↦ ha i (by omega)) hj₁ fun k hk hk' ↦ by
        have := hp i k ⟨hk, hk'.trans hu.2⟩
        infer_instance
    have hi := isPure_subtype_restrictScalars_of_flat_quotient (R := R) (F i (l i))
    have hj' := injective_lTensor_subtype_of_isPure_inclusion
      (isPure_inclusion_of_flat_subquotient (ha i hj₁)) (hi.lTensor_injective K)
    let E := baseChangeSubquotientEquiv hj'
      (Or.inl (ha i (show j ≤ j + 1 by omega)))
    have := Module.Finite.equiv E
    exact ⟨inferInstance, E.finrank_eq.symm.trans
      (TauCeti.Module.finrank_tensorProduct_eq_of_rankAtStalk_eq (funext (hd i j hu)))⟩
  refine (index_filtrationDiagonal_iff_of_surjective (F := G)
    (fun i _ _ h ↦ baseChange_mono K (ha i h)) hl
    (fun i j hj ↦ (hg i j hj).1) (fun i j hj ↦ (hg i j hj).2) ?_ ?_).mpr ?_
  · rw [filtrationDiagonal_def]
    exact hs.1
  · rw [intersectionStep_def]
    exact hs.2.1
  · rw [intersectionStep_def]
    exact (congrArg (Nat.cast : ℕ → ℤ) hs.2.2).trans hte

end Submodule.HasDiagonalRank
