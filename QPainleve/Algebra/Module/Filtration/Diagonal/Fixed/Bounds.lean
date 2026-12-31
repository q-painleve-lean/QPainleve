/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Fixed.Fiber
public import QPainleve.Algebra.Module.Filtration.Diagonal.Raise
import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Defects

/-! # Independent bounds on moving rows with prescribed fixed equations -/

public section

open LinearMap Module Function

namespace Submodule.HasDiagonalRank

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F : ι → ℤ → Submodule R M} {c : ι → ℤ} {b : ι → ℕ}

local notation "I" => {i // b i = 0}

variable [Fintype ι] [Nontrivial R] {r : ℕ} (H : HasDiagonalRank (fun i ↦ F i (c i)) r)
    {l : ι → ℤ} {d : ι → ℤ → ℕ}
    (ha : ∀ i j, (b i = 0 → min (l i) (c i) ≤ j) →
      j < (if b i = 0 then max (l i) (c i) else c i) → F i (j + 1) ≤ F i j)
    (hx : ∀ i, b i ≠ 0 → (⨆ j ≤ c i, F i j) = ⊤)
    (hf : ∀ i j, (b i = 0 → min (l i) (c i) ≤ j) →
      j < (if b i = 0 then max (l i) (c i) else c i) →
      Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i j, (b i = 0 → min (l i) (c i) ≤ j) →
      j < (if b i = 0 then max (l i) (c i) else c i) →
      Projective R ((F i j).Subquotient (F i (j + 1))))
    (hd : ∀ i j, (b i = 0 → min (l i) (c i) ≤ j) →
      j < (if b i = 0 then max (l i) (c i) else c i) →
      ∀ p : PrimeSpectrum R, rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i j)
    (hs : ∀ m : Ideal R, m.IsMaximal → ∃ (K : Type*) (_ : Ring K) (_ : Algebra R K),
      m • (⊤ : Submodule R K) ≠ ⊤ ∧
        Surjective (LinearMap.pi fun i : {i // b i = 0} ↦ ((F i (l i)).baseChange K).mkQ))

include H ha hx hf hp hd hs

/-- At prescribed fixed bounds, solving just the fixed equations above
the closed points gives a box of simultaneous lifts with the original
signed index. The moving bounds may be lowered independently. -/
theorem exists_forall_of_fixed_fibers :
    ∃ n : ℕ, ∀ a : ι → ℤ, (∀ i, b i = 0 → a i = l i) →
      (∀ i, b i ≠ 0 → a i ≤ c i - (n : ℤ) * b i) →
        ∃ t : ℕ, HasDiagonalRank (fun i ↦ F i (a i)) t ∧
          (t : ℤ) = (r : ℤ) +
            ↑(∑ i, ∑ j : Set.Ico (min (a i) (c i)) (c i), d i j) -
            ↑(∑ i, ∑ j : Set.Ico (min (a i) (c i)) (a i), d i j) := by
  let z i := if b i = 0 then l i else c i
  let G (i : ι) (j : ℤ) := F i (min j (z i))
  have hg (i) (hi : b i ≠ 0) : Antitone (G i) := by
    intro x y hxy
    refine filtrationInterval_le_of_steps (F := F i) ?_ (min_le_min hxy (le_refl (z i)))
    intro j _ hj
    apply ha i j (fun h ↦ (hi h).elim)
    simpa only [z, ite_eq_right hi] using (hj.trans_le (min_le_right y (z i)))
  have hex (i) (hi : b i ≠ 0) : ⨆ j, G i j = ⊤ := by
    refine top_unique ((hx i hi).ge.trans (iSup₂_le fun j hj ↦ ?_))
    exact le_iSup_of_le j (by simp [G, z, hi, min_eq_left hj])
  have ht (i) : Module.Finite R ((F i (c i)).Subquotient (G i (z i))) := by
    rw [show G i (z i) = F i (z i) from congrArg (F i) (min_self _)]
    rcases le_total (z i) (c i) with h | h
    · have hle : F i (c i) ≤ F i (z i) := by
        refine filtrationInterval_le_of_steps ?_ h
        intro j hj hj'
        apply ha i j
        · intro hi
          rw [show z i = l i from ite_eq_left hi] at hj
          exact (min_le_left _ _).trans hj
        · split
          · exact hj'.trans_le (le_max_right _ _)
          · exact hj'
      have := Subquotient.subsingleton_iff.mpr hle
      infer_instance
    have hu : z i ≤ (if b i = 0 then max (l i) (c i) else c i) := by
      unfold z
      split <;> simp
    exact finite_filtrationInterval (F := F i)
      (fun j hj hj' ↦ ha i j (fun _ ↦ (min_le_right _ _).trans hj) (hj'.trans_le hu)) h
      (fun j hj hj' ↦ hf i j (fun _ ↦ (min_le_right _ _).trans hj) (hj'.trans_le hu))
  have hq : Module.Finite R ((∀ i, M ⧸ G i (z i)) ⧸ LinearMap.range (filtrationDiagonal G z)) := by
    rw [filtrationDiagonal_def]
    apply Subquotient.finite_cokernel_pi_mkQ_of_subquotient (fun i ↦ F i (c i))
    rw [range_eq_top.mpr H.surjective]
    infer_instance
  obtain ⟨n, hn⟩ := exists_surjective_filtrationDiagonal_weighted_of_fibers hg hex hq
    (by
      intro m hm
      obtain ⟨K, _, _, hK, hh⟩ := hs m hm
      refine ⟨K, inferInstance, inferInstance, hK, ?_⟩
      have hz : (fun i : I ↦ min (z i) (z i)) = fun i : I ↦ l i := by
        funext i
        simp [z, i.property]
      exact (congrArg (fun a : I → ℤ ↦
        Surjective (LinearMap.pi fun i : I ↦ ((F i (a i)).baseChange K).mkQ)) hz).mpr hh)
  rw [filtrationDiagonal_def] at hn
  refine ⟨n, fun a h₀ h₁ ↦ ?_⟩
  have hm (i) : a i ≤ z i - (n : ℤ) * b i := by
    by_cases h : b i = 0
    · simp [z, h, h₀ i h]
    · simpa [z, h] using h₁ i h
  have hv (i) (j : ℤ) (hj : j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)))
      (hi : b i = 0) : min (l i) (c i) ≤ j := by
    rw [← h₀ i hi]
    exact hj.1
  have hu (i) (j : ℤ) (hj : j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i))) :
      j < (if b i = 0 then max (l i) (c i) else c i) := by
    refine hj.2.trans_le ?_
    split
    · rw [h₀ i ‹_›]
    · exact max_le ((h₁ i ‹_›).trans (sub_le_self _ (by positivity))) le_rfl
  refine H.of_surjective_eq_sum (fun i j hj hj' ↦
    ha i j (hv i j ⟨hj, hj'⟩) (hu i j ⟨hj, hj'⟩)) ?_
    (fun i j hj ↦ hf i j (hv i j hj) (hu i j hj))
    (fun i j hj ↦ hp i j (hv i j hj) (hu i j hj)) d
    (fun i j hj ↦ hd i j (hv i j hj) (hu i j hj))
  rw [filtrationDiagonal_def]
  refine Subquotient.surjective_pi_mkQ_of_le _ _ (fun i ↦ ?_) hn
  by_cases hi : b i = 0
  · simp [G, z, hi, h₀ i hi]
  · have hle : G i (a i) = F i (a i) := by
      exact congrArg (F i) (min_eq_left ((hm i).trans (sub_le_self _ (by positivity))))
    exact (hg i hi (hm i)).trans_eq hle

end Submodule.HasDiagonalRank
