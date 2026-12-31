/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Index
import QPainleve.Algebra.Module.Filtration.Diagonal.Exhaustive
public import QPainleve.Algebra.Module.Filtration.Diagonal.Finiteness
public import QPainleve.Algebra.Module.Filtration.Interval
public import QPainleve.Algebra.Module.Filtration.Grade.Lattice

/-!
# Index of the diagonal of a family of filtrations

For exhaustive decreasing filtrations with finite grades of constant
dimension, the kernel and cokernel at a cut c are finite-dimensional with
index e minus the weighted sum of the bounds exactly when some common
lower bound gives a surjective diagonal with the predicted kernel dimension.
This includes bounds at which both cohomology groups are nonzero.
-/

public section

namespace Submodule

open LinearMap Module Subquotient

variable {ι K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    {F : ι → ℤ → Submodule K M} (ha : ∀ i, Antitone (F i))
    (hf : ∀ i s, Module.Finite K ((F i s).Subquotient (F i (s + 1))))
    {d : ι → ℕ} (hd : ∀ i s, finrank K ((F i s).Subquotient (F i (s + 1))) = d i)

include ha in
/-- Moving to tighter bounds subtracts the dimensions of the intervening
intervals. The reference diagonal can have a nonzero cokernel. -/
theorem index_filtrationDiagonal_of_le [Fintype ι] {l c : ι → ℤ} (h : l ≤ c)
    (ht : ∀ i, Module.Finite K ((F i (l i)).Subquotient (F i (c i))))
    (hl : Module.Finite K (intersectionStep F l))
    (hq : Module.Finite K ((∀ i, M ⧸ F i (l i)) ⧸ LinearMap.range (filtrationDiagonal F l))) :
    (filtrationDiagonal F c).index = (filtrationDiagonal F l).index -
      ∑ i, (finrank K ((F i (l i)).Subquotient (F i (c i))) : ℤ) := by
  rw [intersectionStep_def] at hl
  simp only [filtrationDiagonal_def]
  exact index_pi_mkQ_of_le (fun i ↦ F i (l i)) (fun i ↦ F i (c i)) (fun i ↦ ha i (h i))
    hl (by rw [← filtrationDiagonal_def]; exact hq)

variable [Fintype ι] {e : ℤ}

include ha in
/-- Comparing two tuples through their pointwise minimum gives a signed
sum of interval dimensions for varying grades. -/
theorem index_filtrationDiagonal {b : ι → ℤ}
    (hb : Module.Finite K (intersectionStep F b))
    (hq : Module.Finite K ((∀ i, M ⧸ F i (b i)) ⧸ LinearMap.range (filtrationDiagonal F b)))
    (c : ι → ℤ)
    (htb : ∀ i, Module.Finite K ((F i ((b ⊓ c) i)).Subquotient (F i (b i))))
    (htc : ∀ i, Module.Finite K ((F i ((b ⊓ c) i)).Subquotient (F i (c i)))) :
    (filtrationDiagonal F c).index = (filtrationDiagonal F b).index +
      ∑ i, ((finrank K ((F i ((b ⊓ c) i)).Subquotient (F i (b i))) : ℤ) -
        finrank K ((F i ((b ⊓ c) i)).Subquotient (F i (c i)))) := by
  let l := b ⊓ c
  have hl : l ≤ b := inf_le_left
  have hc : l ≤ c := inf_le_right
  have ht := finite_intersectionStep_of_le ha hl
    (fun i ↦ by have := htb i; infer_instance) hb
  let p := LinearMap.piMap fun i ↦ factor (ha i (hl i))
  have he : p ∘ₗ filtrationDiagonal F b = filtrationDiagonal F l := by
    exact piMap_factor_comp_filtrationDiagonal F ha hl
  have hu : Module.Finite K ((∀ i, M ⧸ F i (l i)) ⧸ LinearMap.range (filtrationDiagonal F l)) := by
    rw [← he, range_comp]
    have hs : Function.Surjective p :=
      Function.Surjective.piMap fun i ↦ factor_surjective (ha i (hl i))
    have hqp : Module.Finite K ((∀ i, M ⧸ F i (l i)) ⧸ LinearMap.range p) := by
      rw [range_eq_top.mpr hs]
      infer_instance
    infer_instance
  rw [index_filtrationDiagonal_of_le ha hc htc ht hu,
    index_filtrationDiagonal_of_le ha hl htb ht hu, Finset.sum_sub_distrib]
  exact (sub_add_sub_cancel _ _ _).symm

include ha hf hd in
/-- For constant grade dimensions the signed change is the weighted sum
of the changes in the bounds. -/
theorem index_filtrationDiagonal_weighted {b : ι → ℤ}
    (hb : Module.Finite K (intersectionStep F b))
    (hq : Module.Finite K ((∀ i, M ⧸ F i (b i)) ⧸ LinearMap.range (filtrationDiagonal F b)))
    (c : ι → ℤ) :
    (filtrationDiagonal F c).index = (filtrationDiagonal F b).index -
      ∑ i, (c i - b i) * (d i : ℤ) := by
  have htb i := finite_filtrationInterval (F := F i) (fun _ _ _ ↦ ha i (by omega))
    (show (b ⊓ c) i ≤ b i from inf_le_left) (fun j _ _ ↦ hf i j)
  have htc i := finite_filtrationInterval (F := F i) (fun _ _ _ ↦ ha i (by omega))
    (show (b ⊓ c) i ≤ c i from inf_le_right) (fun j _ _ ↦ hf i j)
  rw [index_filtrationDiagonal ha hb hq c htb htc, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.inf_apply]
  rw [finrank_filtrationInterval (ha i) (fun j _ ↦ hf i j) (d i) (fun j _ ↦ hd i j)
      (min_le_left (b i) (c i)),
    finrank_filtrationInterval (ha i) (fun j _ ↦ hf i j) (d i) (fun j _ ↦ hd i j)
      (min_le_right (b i) (c i))]
  ring

include ha in
/-- A surjective diagonal at a lower cut with finite kernel determines
both defects and the index at a higher cut. The filtrations may have
proper union in the ambient module. -/
theorem index_filtrationDiagonal_iff_of_surjective {l c : ι → ℤ} (hle : l ≤ c)
    (hf : ∀ i, ∀ j ∈ Finset.Ico (l i) (c i), Module.Finite K ((F i j).Subquotient (F i (j + 1))))
    (hd : ∀ i, ∀ j ∈ Finset.Ico (l i) (c i),
      finrank K ((F i j).Subquotient (F i (j + 1))) = d i)
    (hs : Function.Surjective (filtrationDiagonal F l))
    (hl : Module.Finite K (intersectionStep F l)) :
    (Module.Finite K (intersectionStep F c) ∧
      Module.Finite K ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) ∧
      (filtrationDiagonal F c).index = e - ∑ i, c i * (d i : ℤ)) ↔
    (finrank K (intersectionStep F l) : ℤ) = e - ∑ i, l i * (d i : ℤ) := by
  have hq : Module.Finite K ((∀ i, M ⧸ F i (l i)) ⧸
      LinearMap.range (filtrationDiagonal F l)) := by
    rw [range_eq_top.mpr hs]
    infer_instance
  have hb := finite_intersectionStep_of_ge ha hle
  have ht i := finite_filtrationInterval (F := F i) (fun _ _ _ ↦ ha i (by omega))
    (hle i) (fun j hj hj' ↦ hf i j (Finset.mem_Ico.mpr ⟨hj, hj'⟩))
  have hc := finite_cokernel_filtrationDiagonal_of_le ha hle ht hq
  rw [and_iff_right hb, and_iff_right hc, index_filtrationDiagonal_of_le ha hle ht hl hq,
    index_of_surjective hs, ker_filtrationDiagonal]
  simp only [finrank_filtrationInterval (ha _) (hf _) (d _) (hd _) (hle _),
    sub_mul, Finset.sum_sub_distrib]
  omega

include ha in
/-- Field criterion at any cut, with arbitrary prescribed index.
The reverse implication only uses the common lower bound. -/
theorem index_filtrationDiagonal_iff (hex : ∀ i, ⨆ j, F i j = ⊤) (c : ι → ℤ)
    (hf : ∀ i j, j < c i → Module.Finite K ((F i j).Subquotient (F i (j + 1))))
    (hd : ∀ i j, j < c i → finrank K ((F i j).Subquotient (F i (j + 1))) = d i) :
    (Module.Finite K (intersectionStep F c) ∧
      Module.Finite K ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) ∧
      (filtrationDiagonal F c).index = e - ∑ i, c i * (d i : ℤ)) ↔
    ∃ n : ℕ, (fun _ ↦ -(n : ℤ)) ≤ c ∧
      Function.Surjective (filtrationDiagonal F (fun _ ↦ -(n : ℤ))) ∧
      Module.Finite K (intersectionStep F (fun _ ↦ -(n : ℤ))) ∧
      (finrank K (intersectionStep F (fun _ ↦ -(n : ℤ))) : ℤ) =
        e + n * ∑ i, (d i : ℤ) := by
  have he (n : ℕ) (hle : (fun _ ↦ -(n : ℤ)) ≤ c)
      (hs : Function.Surjective (filtrationDiagonal F (fun _ ↦ -(n : ℤ))))
      (hn : Module.Finite K (intersectionStep F (fun _ ↦ -(n : ℤ)))) :=
    index_filtrationDiagonal_iff_of_surjective ha (d := d) (e := e) hle
      (fun i j hj ↦ hf i j (Finset.mem_Ico.mp hj).2)
      (fun i j hj ↦ hd i j (Finset.mem_Ico.mp hj).2) hs hn
  simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, sub_neg_eq_add] at he
  constructor
  · rintro ⟨hb, hc, hi⟩
    obtain ⟨n, hle, hs⟩ := exists_surjective_pi_mkQ ha hex c
    have hn := finite_intersectionStep_of_le ha hle
      (fun i ↦ by
        have := finite_filtrationInterval (F := F i) (fun _ _ _ ↦ ha i (by omega))
          (hle i) (fun j _ hj ↦ hf i j hj)
        infer_instance) hb
    exact ⟨n, hle, hs, hn, (he n hle hs hn).mp ⟨hb, hc, hi⟩⟩
  · rintro ⟨n, hle, hs, hn, hi⟩
    exact (he n hle hs hn).mpr hi

include ha in
/-- For filtrations admitting shifts in primitive directions the initial
grades determine the index change from any cut with finite defects. -/
theorem index_filtrationDiagonal_of_lattice_shifts {N : Type*} [AddCommGroup N] {v : ι → N}
    (ht : ∀ i (m : Dual ℤ N), ∃ T : M ≃ₗ[K] M, ∀ n,
      (F i n).map T.toLinearMap = F i (n + m (v i)))
    (hp : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (hg : ∀ i, Module.Finite K ((F i 0).Subquotient (F i 1)))
    {b : ι → ℤ} (hk : Module.Finite K (ker (filtrationDiagonal F b)))
    (hq : Module.Finite K ((∀ i, M ⧸ F i (b i)) ⧸ LinearMap.range (filtrationDiagonal F b)))
    (c : ι → ℤ) :
    (filtrationDiagonal F c).index = (filtrationDiagonal F b).index -
      ∑ i, (c i - b i) * (finrank K ((F i 0).Subquotient (F i 1)) : ℤ) := by
  rw [ker_filtrationDiagonal] at hk
  have he i := nonempty_gradeEquiv_of_lattice_shifts (F := F i) (ht i) (hp i)
  refine index_filtrationDiagonal_weighted ha ?_ ?_ hk hq c
  · intro i n
    obtain ⟨e⟩ := he i n
    exact Module.Finite.equiv e
  · intro i n
    obtain ⟨e⟩ := he i n
    exact e.finrank_eq.symm

end Submodule
