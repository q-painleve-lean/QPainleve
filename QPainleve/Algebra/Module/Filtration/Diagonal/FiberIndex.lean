/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Weighted
public import QPainleve.Algebra.Module.Filtration.Diagonal.Index
import Mathlib.Order.Interval.Set.ProjIcc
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
    (H : HasDiagonalRank (fun i ↦ F i (c i)) r) (a : ι → ℤ)
    (ha : ∀ i, AntitoneOn (F i) (Set.Icc (min (a i) (c i)) (max (a i) (c i))))
    (hfl : ∀ i, Module.Flat R (M ⧸ F i (min (a i) (c i))))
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
  have hstep (i) (j : ℤ) (hj : j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i))) :
      F i (j + 1) ≤ F i j :=
    ha i ⟨hj.1, hj.2.le⟩ ⟨hj.1.trans (by omega), Int.add_one_le_iff.mpr hj.2⟩ (by omega)
  obtain ⟨t, ht, hte⟩ := H.lower_index (fun i j hj hj' ↦ hstep i j (hm i j ⟨hj, hj'⟩)) hc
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
      (fun k hk hk' ↦ hstep i k ⟨hk, hk'.trans hu.2⟩) hj₁ fun k hk hk' ↦ by
        have := hp i k ⟨hk, hk'.trans hu.2⟩
        infer_instance
    have hi := isPure_subtype_restrictScalars_of_flat_quotient (R := R) (F i (l i))
    have hle : F i j ≤ F i (l i) :=
      ha i ⟨le_rfl, hj₁.trans hu.2.le⟩ ⟨hj₁, hu.2.le⟩ hj₁
    have hj' := injective_lTensor_subtype_of_isPure_inclusion
      (isPure_inclusion_of_flat_subquotient hle) (hi.lTensor_injective K)
    let E := baseChangeSubquotientEquiv hj' (Or.inl (hstep i j hu))
    have := Module.Finite.equiv E
    exact ⟨inferInstance, E.finrank_eq.symm.trans
      (TauCeti.Module.finrank_tensorProduct_eq_of_rankAtStalk_eq (funext (hd i j hu)))⟩
  let cut (u : ι → ℤ) (i : ι) : ℤ := Set.projIcc (l i) (a i) (hl i) (u i)
  have cut_l : cut l = l := by funext i; simp only [cut, Set.projIcc_left]
  have cut_a : cut a = a := by funext i; simp only [cut, Set.projIcc_right]
  let B i j := G i (Set.projIcc (l i) (a i) (hl i) j)
  have hB (i) : Antitone (B i) := by
    intro x y hxy
    have hmem (j) : (Set.projIcc (l i) (a i) (hl i) j : ℤ) ∈
        Set.Icc (min (a i) (c i)) (max (a i) (c i)) := by
      have hj := (Set.projIcc (l i) (a i) (hl i) j).property
      exact ⟨hj.1, hj.2.trans (le_max_left _ _)⟩
    exact baseChange_mono K (ha i (hmem x) (hmem y) (Set.monotone_projIcc (hl i) hxy))
  have hjet (i) (j : ℤ) (hj : j ∈ Finset.Ico (l i) (a i)) :
      Module.Finite K ((B i j).Subquotient (B i (j + 1))) ∧
        finrank K ((B i j).Subquotient (B i (j + 1))) = d i := by
    obtain ⟨hx, hy⟩ := Finset.mem_Ico.mp hj
    unfold B
    rw [Set.projIcc_of_mem (hl i) (x := j) ⟨hx, hy.le⟩,
      Set.projIcc_of_mem (hl i) (x := j + 1) ⟨hx.trans (by omega), Int.add_one_le_iff.mpr hy⟩]
    exact hg i j hj
  have hs' : Function.Surjective (filtrationDiagonal B l) := by
    rw [filtrationDiagonal_def]
    exact (congrArg (fun u : ι → ℤ ↦ Function.Surjective (LinearMap.pi fun i ↦ (G i (u i)).mkQ))
      cut_l).mpr hs.1
  have hbase : intersectionStep B l = ⨅ i, G i (l i) := by
    rw [intersectionStep_def]
    exact congrArg (fun u : ι → ℤ ↦ ⨅ i, G i (u i)) cut_l
  have hf' : Module.Finite K (intersectionStep B l) := by
    rw [hbase]
    exact hs.2.1
  have he' : (finrank K (intersectionStep B l) : ℤ) = e - ∑ i, l i * (d i : ℤ) := by
    rw [hbase]
    exact (congrArg (Nat.cast : ℕ → ℤ) hs.2.2).trans hte
  have hidx := (index_filtrationDiagonal_iff_of_surjective hB hl
    (fun i j hj ↦ (hjet i j hj).1) (fun i j hj ↦ (hjet i j hj).2) hs' hf').mpr he'
  rw [intersectionStep_def, filtrationDiagonal_def] at hidx ⊢
  exact (congrArg (fun u : ι → ℤ ↦
    Module.Finite K ↥(⨅ i, G i (u i)) ∧
      Module.Finite K ((∀ i, TensorProduct R K M ⧸ G i (u i)) ⧸
        LinearMap.range (LinearMap.pi fun i ↦ (G i (u i)).mkQ)) ∧
      (LinearMap.pi fun i ↦ (G i (u i)).mkQ).index = e - ∑ i, a i * (d i : ℤ)) cut_a).mp hidx

end Submodule.HasDiagonalRank
