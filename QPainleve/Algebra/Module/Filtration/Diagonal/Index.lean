/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Index
public import QPainleve.Algebra.Module.Filtration.Intersection
import QPainleve.Algebra.Module.Filtration.Diagonal.Exhaustive
public import QPainleve.Algebra.Module.Filtration.Diagonal.Finiteness

/-!
# Index of the diagonal of a family of filtrations

For exhaustive decreasing filtrations with finite grades of constant
dimension, the kernel and cokernel at zero are finite-dimensional with
index e exactly when some common lower bound gives a surjective diagonal
with the predicted kernel dimension. This computes the index at every
tuple, including bounds at which both cohomology groups are nonzero.
-/

public section

namespace Submodule

open LinearMap Module Subquotient

variable {ι K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    {F : ι → ℤ → Submodule K M} (ha : ∀ i, Antitone (F i))
    (hf : ∀ i s, Module.Finite K ((F i s).Subquotient (F i (s + 1))))
    {d : ι → ℕ} (hd : ∀ i s, finrank K ((F i s).Subquotient (F i (s + 1))) = d i)

open Subquotient

include ha hf in
/-- Moving to tighter bounds subtracts the dimensions of the intervening
intervals. The reference diagonal can have a nonzero cokernel. -/
theorem index_filtrationDiagonal_of_le [Fintype ι] {l c : ι → ℤ} (h : l ≤ c)
    (hl : Module.Finite K (intersectionStep F l))
    (hq : Module.Finite K ((∀ i, M ⧸ F i (l i)) ⧸ LinearMap.range (filtrationDiagonal F l))) :
    (filtrationDiagonal F c).index = (filtrationDiagonal F l).index -
      ∑ i, (finrank K ((F i (l i)).Subquotient (F i (c i))) : ℤ) := by
  let p := LinearMap.piMap fun i ↦ factor (ha i (h i))
  have he : p ∘ₗ filtrationDiagonal F c = filtrationDiagonal F l := by
    rw [filtrationDiagonal_def, filtrationDiagonal_def]
    rfl
  have hs : Function.Surjective p :=
    Function.Surjective.piMap fun i ↦ factor_surjective (ha i (h i))
  have ht (i : ι) := finite_filtrationInterval (ha i) (hf i) (h i)
  let e := kerPiFactorEquiv (fun i ↦ F i (l i)) (fun i ↦ F i (c i)) (fun i ↦ ha i (h i))
  have hp : Module.Finite K p.ker := Module.Finite.equiv e.symm
  have hk : Module.Finite K (ker (filtrationDiagonal F c)) := by
    rw [ker_filtrationDiagonal]
    exact Module.Finite.of_injective _ (inclusion_injective (antitone_intersectionStep F ha h))
  have hqp : Module.Finite K ((∀ i, M ⧸ F i (l i)) ⧸ LinearMap.range p) := by
    rw [range_eq_top.mpr hs]
    infer_instance
  have : Module.Finite K ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) := by
    rw [← he] at hq
    exact finite_cokernel_of_comp_surjective _ p hs
  rw [← he, index_comp, index_of_surjective hs, e.finrank_eq, finrank_pi_fintype, Nat.cast_sum]
  omega

variable [Fintype ι] {e : ℤ}

include ha hf in
/-- Comparing two tuples through their pointwise minimum gives a signed
sum of interval dimensions for varying grades. -/
theorem index_filtrationDiagonal {b : ι → ℤ}
    (hb : Module.Finite K (intersectionStep F b))
    (hq : Module.Finite K ((∀ i, M ⧸ F i (b i)) ⧸ LinearMap.range (filtrationDiagonal F b)))
    (c : ι → ℤ) :
    (filtrationDiagonal F c).index = (filtrationDiagonal F b).index +
      ∑ i, ((finrank K ((F i ((b ⊓ c) i)).Subquotient (F i (b i))) : ℤ) -
        finrank K ((F i ((b ⊓ c) i)).Subquotient (F i (c i)))) := by
  let l := b ⊓ c
  have hl : l ≤ b := inf_le_left
  have hc : l ≤ c := inf_le_right
  have ht := finite_intersectionStep_of_le ha hl (fun i s ↦ by
    have := hf i s
    infer_instance) hb
  let p := LinearMap.piMap fun i ↦ factor (ha i (hl i))
  have he : p ∘ₗ filtrationDiagonal F b = filtrationDiagonal F l := by
    rw [filtrationDiagonal_def, filtrationDiagonal_def]
    rfl
  have hu : Module.Finite K ((∀ i, M ⧸ F i (l i)) ⧸ LinearMap.range (filtrationDiagonal F l)) := by
    rw [← he, range_comp]
    have hs : Function.Surjective p :=
      Function.Surjective.piMap fun i ↦ factor_surjective (ha i (hl i))
    have hqp : Module.Finite K ((∀ i, M ⧸ F i (l i)) ⧸ LinearMap.range p) := by
      rw [range_eq_top.mpr hs]
      infer_instance
    infer_instance
  rw [index_filtrationDiagonal_of_le ha hf hc ht hu,
    index_filtrationDiagonal_of_le ha hf hl ht hu, Finset.sum_sub_distrib]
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
  rw [index_filtrationDiagonal ha hf hb hq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.inf_apply]
  rw [finrank_filtrationInterval (ha i) (hf i) (d i) (hd i) (min_le_left (b i) (c i)),
    finrank_filtrationInterval (ha i) (hf i) (d i) (hd i) (min_le_right (b i) (c i))]
  ring

include ha hf hd in
/-- Field criterion at the zero tuple, with arbitrary prescribed index.
The reverse implication only uses the common lower bound. -/
theorem index_filtrationDiagonal_zero_iff (hex : ∀ i, ⨆ j, F i j = ⊤) :
    (Module.Finite K (intersectionStep F 0) ∧
      Module.Finite K ((∀ i, M ⧸ F i 0) ⧸ LinearMap.range (filtrationDiagonal F 0)) ∧
      (filtrationDiagonal F 0).index = e) ↔
    ∃ n : ℕ, Function.Surjective (filtrationDiagonal F (fun _ ↦ -(n : ℤ))) ∧
      Module.Finite K (intersectionStep F (fun _ ↦ -(n : ℤ))) ∧
      (finrank K (intersectionStep F (fun _ ↦ -(n : ℤ))) : ℤ) =
        e + n * ∑ i, (d i : ℤ) := by
  have he (n : ℕ) (hs : Function.Surjective (filtrationDiagonal F (fun _ ↦ -(n : ℤ))))
      (hn : Module.Finite K (intersectionStep F (fun _ ↦ -(n : ℤ)))) :
      (filtrationDiagonal F 0).index = e ↔
        (finrank K (intersectionStep F (fun _ ↦ -(n : ℤ))) : ℤ) =
          e + n * ∑ i, (d i : ℤ) := by
    have hq : Module.Finite K ((∀ i, M ⧸ F i (-(n : ℤ))) ⧸
        LinearMap.range (filtrationDiagonal F (fun _ ↦ -(n : ℤ)))) := by
      rw [range_eq_top.mpr hs]
      infer_instance
    rw [index_filtrationDiagonal_weighted ha hf hd hn hq 0, index_of_surjective hs,
      ker_filtrationDiagonal, sub_eq_iff_eq_add, Finset.mul_sum]
    simp
  constructor
  · rintro ⟨h0, hc, hi⟩
    obtain ⟨n, hs⟩ := exists_surjective_pi_mkQ ha hex 0
    have hn := finite_intersectionStep_of_le ha
      (show (fun _ ↦ -(n : ℤ)) ≤ (0 : ι → ℤ) from fun _ ↦ by simp)
      (fun i s ↦ by have := hf i s; infer_instance) h0
    exact ⟨n, hs, hn, (he n hs hn).mp hi⟩
  · rintro ⟨n, hs, hn, hi⟩
    obtain ⟨h0, hc⟩ := finite_filtrationDiagonal_of_le ha hf
      (show (fun _ ↦ -(n : ℤ)) ≤ (0 : ι → ℤ) from fun _ ↦ by simp) hs (by infer_instance)
    exact ⟨h0, hc, (he n hs hn).mpr hi⟩

end Submodule
