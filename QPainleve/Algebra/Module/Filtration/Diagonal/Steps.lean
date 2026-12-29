/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Weighted

/-! # The diagonal rank along finite increasing chains -/

public section

namespace Submodule.HasDiagonalRank

open Module

variable {ι R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] [Fintype ι]
    {P : ι → ℕ → Submodule R W} {r : ℕ}

/-- The rank at independently chosen stages is the initial rank plus
the sum of the intervening ranks. Only the finite initial segments
ending at the requested stages enter the hypotheses. -/
theorem of_steps (h : HasDiagonalRank (fun i ↦ P i 0) r)
    (m : ι → ℕ) (d : ∀ i, Fin (m i) → ℕ)
    (hstep : ∀ i (j : Fin (m i)), P i j ≤ P i (j.val + 1) ∧
      Module.Finite R ((P i (j.val + 1)).Subquotient (P i j)) ∧
      Projective R ((P i (j.val + 1)).Subquotient (P i j)) ∧
      ∀ p : PrimeSpectrum R,
        rankAtStalk ((P i (j.val + 1)).Subquotient (P i j)) p = d i j) :
    HasDiagonalRank (fun i ↦ P i (m i)) (r + ∑ i, ∑ j, d i j) := by
  let F (i : ι) (j : ℤ) := P i (-j).toNat
  let l (i : ι) : ℤ := -(m i : ℤ)
  let c (_ : ι) : ℤ := 0
  let a (i : ι) (j : ℤ) := if hj : (-(j + 1)).toNat < m i then
      d i ⟨_, hj⟩ else 0
  have ht (i : ι) (j : ℤ) (hj : j ∈ Set.Ico (l i) (c i)) :
      F i (j + 1) ≤ F i j ∧
      Module.Finite R ((F i j).Subquotient (F i (j + 1))) ∧
      Projective R ((F i j).Subquotient (F i (j + 1))) ∧
      ∀ p : PrimeSpectrum R, rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = a i j := by
    change -(m i : ℤ) ≤ j ∧ j < 0 at hj
    have hk : (-(j + 1)).toNat < m i := by omega
    unfold F a
    rw [dite_eq_left hk, show (-j).toNat = (-(j + 1)).toNat + 1 by omega]
    exact hstep i ⟨_, hk⟩
  have hsum (i : ι) : ∑ j : Set.Ico (l i) (c i), a i j = ∑ j, d i j := by
    let e : Fin (m i) → Set.Ico (l i) (c i) := fun j ↦
      ⟨-(j.val : ℤ) - 1, by simp only [Set.mem_Ico, l, c]; omega⟩
    symm
    refine Fintype.sum_bijective e ?_ _ _ fun j ↦ by simp [e, a, j.isLt]
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j k he ↦ ?_, by simp [l, c]⟩
    simpa [e, Fin.ext_iff] using he
  have hr := HasDiagonalRank.of_le (F := F) (c := c) (l := l) h
    (fun i j hj hk ↦ (ht i j ⟨hj, hk⟩).1) (fun i ↦ by simp [l, c])
    (fun i j hj ↦ (ht i j hj).2.1) (fun i j hj ↦ (ht i j hj).2.2.1) a
    (fun i j hj ↦ (ht i j hj).2.2.2)
  simp_rw [hsum] at hr
  simpa [F, l] using hr

end Submodule.HasDiagonalRank
