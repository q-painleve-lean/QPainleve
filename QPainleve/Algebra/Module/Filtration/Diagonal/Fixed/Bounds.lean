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
    {F : ι → ℤ → Submodule R M} {c : ι → ℤ} {p : ι → Prop}

local notation "I" => Subtype p

variable [Fintype ι] [Nontrivial R] {r : ℕ} (H : HasDiagonalRank (fun i ↦ F i (c i)) r)
    {l : ι → ℤ} {d : ι → ℤ → ℕ}
    (ha : ∀ i j, (p i → min (l i) (c i) ≤ j) →
      (j < c i ∨ p i ∧ j < l i) → F i (j + 1) ≤ F i j)
    (hx : ∀ i, ¬p i → (⨆ j ≤ c i, F i j) = ⊤)
    (hf : ∀ i j, (p i → min (l i) (c i) ≤ j) →
      (j < c i ∨ p i ∧ j < l i) →
      Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i j, (p i → min (l i) (c i) ≤ j) →
      (j < c i ∨ p i ∧ j < l i) →
      Projective R ((F i j).Subquotient (F i (j + 1))))
    (hd : ∀ i j, (p i → min (l i) (c i) ≤ j) →
      (j < c i ∨ p i ∧ j < l i) →
      ∀ q : PrimeSpectrum R, rankAtStalk ((F i j).Subquotient (F i (j + 1))) q = d i j)
    (hs : ∀ m : Ideal R, m.IsMaximal → ∃ (K : Type*) (_ : Ring K) (_ : Algebra R K),
      m • (⊤ : Submodule R K) ≠ ⊤ ∧
        Surjective (LinearMap.pi fun i : Subtype p ↦ ((F i (l i)).baseChange K).mkQ))

include H ha hx hf hp hd hs

/-- At prescribed fixed bounds, solving just the fixed equations above
the closed points gives a box of simultaneous lifts with the original
signed index. The moving bounds may be lowered independently. -/
theorem exists_forall_of_fixed_fibers :
    ∃ n : ℕ, ∀ a : ι → ℤ, (∀ i, p i → a i = l i) →
      (∀ i, ¬p i → a i ≤ c i - (n : ℤ)) →
        ∃ t : ℕ, HasDiagonalRank (fun i ↦ F i (a i)) t ∧
          (t : ℤ) = (r : ℤ) +
            ↑(∑ i, ∑ j : Set.Ico (min (a i) (c i)) (c i), d i j) -
            ↑(∑ i, ∑ j : Set.Ico (min (a i) (c i)) (a i), d i j) := by
  classical
  let b (i : ι) : ℕ := if p i then 0 else 1
  have hb (i) : b i = 0 ↔ p i := by simp [b]
  let z i := if p i then l i else c i
  have hg (i) (hi : ¬p i) : AntitoneOn (F i) (Set.Iic (z i)) := by
    intro x _ y hy hxy
    refine filtrationInterval_le_of_steps (F := F i) ?_ hxy
    intro j _ hj
    apply ha i j (fun h ↦ (hi h).elim)
    exact .inl (by simpa only [z, ite_eq_right hi] using (hj.trans_le (show y ≤ z i from hy)))
  have hex (i) (hi : ¬p i) : (⨆ j ≤ z i, F i j) = ⊤ := by
    simpa only [z, ite_eq_right hi] using hx i hi
  have ht (i) : Module.Finite R ((F i (c i)).Subquotient (F i (z i))) := by
    rcases le_total (z i) (c i) with h | h
    · have hle : F i (c i) ≤ F i (z i) := by
        refine filtrationInterval_le_of_steps ?_ h
        intro j hj hj'
        apply ha i j
        · intro hi
          rw [show z i = l i from ite_eq_left hi] at hj
          exact (min_le_left _ _).trans hj
        · exact .inl hj'
      have := Subquotient.subsingleton_iff.mpr hle
      infer_instance
    have hu (j : ℤ) (hj : j < z i) : j < c i ∨ p i ∧ j < l i := by
      unfold z at hj
      split at hj
      · exact .inr ⟨‹_›, hj⟩
      · exact .inl hj
    exact finite_filtrationInterval (F := F i)
      (fun j hj hj' ↦ ha i j (fun _ ↦ (min_le_right _ _).trans hj) (hu j hj')) h
      (fun j hj hj' ↦ hf i j (fun _ ↦ (min_le_right _ _).trans hj) (hu j hj'))
  have hq : Module.Finite R ((∀ i, M ⧸ F i (z i)) ⧸ LinearMap.range (filtrationDiagonal F z)) := by
    rw [filtrationDiagonal_def]
    apply Subquotient.finite_cokernel_pi_mkQ_of_subquotient (fun i ↦ F i (c i))
    rw [range_eq_top.mpr H.surjective]
    infer_instance
  obtain ⟨n, hn⟩ := exists_surjective_filtrationDiagonal_weighted_of_fibers (b := b)
    (fun i hi ↦ hg i (mt (hb i).mpr hi)) (fun i hi ↦ hex i (mt (hb i).mpr hi)) hq
    (by
      intro m hm
      obtain ⟨K, _, _, hK, hh⟩ := hs m hm
      refine ⟨K, inferInstance, inferInstance, hK, ?_⟩
      let onto (q : ι → Prop) := Surjective (LinearMap.pi fun i : Subtype q ↦
        ((F i (z i)).baseChange K).mkQ)
      change onto (fun i ↦ b i = 0)
      rw [show (fun i ↦ b i = 0) = p from funext fun i ↦ propext (hb i)]
      have hz : (fun i : I ↦ z i) = fun i : I ↦ l i := by
        funext i
        simp [z, i.property]
      exact (congrArg (fun a : I → ℤ ↦
        Surjective (LinearMap.pi fun i : I ↦ ((F i (a i)).baseChange K).mkQ)) hz).mpr hh)
  rw [filtrationDiagonal_def] at hn
  refine ⟨n, fun a h₀ h₁ ↦ ?_⟩
  have hm (i) : a i ≤ z i - (n : ℤ) * b i := by
    by_cases h : p i
    · simp [z, b, h, h₀ i h]
    · simpa [z, b, h] using h₁ i h
  have hv (i) (j : ℤ) (hj : j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i)))
      (hi : p i) : min (l i) (c i) ≤ j := by
    rw [← h₀ i hi]
    exact hj.1
  have hu (i) (j : ℤ) (hj : j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i))) :
      j < c i ∨ p i ∧ j < l i := by
    rcases lt_max_iff.mp hj.2 with h | h
    · by_cases hi : p i
      · exact .inr ⟨hi, h.trans_eq (h₀ i hi)⟩
      · exact .inl (h.trans_le ((h₁ i hi).trans (sub_le_self _ (by positivity))))
    · exact .inl h
  refine H.of_surjective_eq_sum (fun i j hj hj' ↦
    ha i j (hv i j ⟨hj, hj'⟩) (hu i j ⟨hj, hj'⟩)) ?_
    (fun i j hj ↦ hf i j (hv i j hj) (hu i j hj))
    (fun i j hj ↦ hp i j (hv i j hj) (hu i j hj)) d
    (fun i j hj ↦ hd i j (hv i j hj) (hu i j hj))
  rw [filtrationDiagonal_def]
  refine Subquotient.surjective_pi_mkQ_of_le _ _ (fun i ↦ ?_) hn
  by_cases hi : p i
  · simp [z, b, hi, h₀ i hi]
  · have hle : z i - (n : ℤ) * b i ≤ z i := sub_le_self _ (by positivity)
    exact hg i hi ((hm i).trans hle) hle (hm i)

end Submodule.HasDiagonalRank
