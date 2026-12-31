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
    (ha : ∀ i, Antitone (F i)) (hx : ∀ i, b i ≠ 0 → ⨆ j, F i j = ⊤)
    {l : ι → ℤ} {d : ι → ℕ}
    (hf : ∀ i j, (b i = 0 → min (l i) (c i) ≤ j) →
      j < (if b i = 0 then max (l i) (c i) else c i) →
      Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i j, (b i = 0 → min (l i) (c i) ≤ j) →
      j < (if b i = 0 then max (l i) (c i) else c i) →
      Projective R ((F i j).Subquotient (F i (j + 1))))
    (hd : ∀ i j, (b i = 0 → min (l i) (c i) ≤ j) →
      j < (if b i = 0 then max (l i) (c i) else c i) →
      ∀ p : PrimeSpectrum R, rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i)
    {e : ℤ} (he : (r : ℤ) = e - ∑ i, c i * (d i : ℤ))
    (hs : ∀ m : Ideal R, m.IsMaximal → ∃ (K : Type*) (_ : Ring K) (_ : Algebra R K),
      m • (⊤ : Submodule R K) ≠ ⊤ ∧
        Surjective (LinearMap.pi fun i : {i // b i = 0} ↦ ((F i (l i)).baseChange K).mkQ))

include H ha hx hf hp hd he hs

/-- At prescribed fixed bounds, solving just the fixed equations above
the closed points gives a box of simultaneous lifts with the original
signed index. The moving bounds may be lowered independently. -/
theorem exists_forall_of_fixed_fibers :
    ∃ n : ℕ, ∀ a : ι → ℤ, (∀ i, b i = 0 → a i = l i) →
      (∀ i, b i ≠ 0 → a i ≤ c i - (n : ℤ) * b i) →
        ∃ t : ℕ, HasDiagonalRank (fun i ↦ F i (a i)) t ∧
          (t : ℤ) = e - ∑ i, a i * (d i : ℤ) := by
  let z i := if b i = 0 then l i else c i
  have ht (i) : Module.Finite R ((F i (c i)).Subquotient (F i (z i))) := by
    rcases le_total (z i) (c i) with h | h
    · have := Subquotient.subsingleton_iff.mpr (ha i h)
      infer_instance
    refine finite_filtrationInterval (F := F i) (fun _ _ _ ↦ ha i (by omega)) h
      (fun j hj₁ hj₂ ↦ hf i j (fun _ ↦ (min_le_right _ _).trans hj₁) (hj₂.trans_le ?_))
    unfold z
    split <;> simp
  have hq : Module.Finite R ((∀ i, M ⧸ F i (z i)) ⧸ LinearMap.range (filtrationDiagonal F z)) := by
    rw [filtrationDiagonal_def]
    apply Subquotient.finite_cokernel_pi_mkQ_of_subquotient (fun i ↦ F i (c i))
    rw [range_eq_top.mpr H.surjective]
    infer_instance
  obtain ⟨n, hn⟩ := exists_surjective_filtrationDiagonal_weighted_of_fibers ha hx hq
    (by
      intro m hm
      obtain ⟨K, _, _, hK, hh⟩ := hs m hm
      refine ⟨K, inferInstance, inferInstance, hK, ?_⟩
      have hz : (fun i : I ↦ z i) = fun i : I ↦ l i := funext fun i ↦ ite_eq_left i.property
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
  refine H.of_surjective_index (fun i j _ _ ↦ ha i (by omega)) ?_
    (fun i j hj ↦ hf i j (hv i j hj) (hu i j hj))
    (fun i j hj ↦ hp i j (hv i j hj) (hu i j hj)) d
    (fun i j hj ↦ hd i j (hv i j hj) (hu i j hj)) he
  rw [filtrationDiagonal_def]
  exact Subquotient.surjective_pi_mkQ_of_le _ _ (fun i ↦ ha i (hm i)) hn

end Submodule.HasDiagonalRank
