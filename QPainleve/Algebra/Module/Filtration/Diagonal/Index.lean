/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Index
public import QPainleve.Algebra.Module.Filtration.Intersection
import QPainleve.Algebra.Module.Filtration.Diagonal.Exhaustive
import QPainleve.Algebra.Module.Filtration.Interval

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

section

variable {ι K M : Type*} [Ring K] [AddCommGroup M] [Module K M]
    (F : ι → ℤ → Submodule K M)

/-- The diagonal into the product of the quotients by the specified steps. -/
noncomputable abbrev filtrationDiagonal (c : ι → ℤ) : M →ₗ[K] ∀ i, M ⧸ F i (c i) :=
  LinearMap.pi fun i ↦ (F i (c i)).mkQ

@[simp] theorem ker_filtrationDiagonal (c : ι → ℤ) :
    ker (filtrationDiagonal F c) = intersectionStep F c := by
  rw [filtrationDiagonal, ker_pi, intersectionStep_def]
  exact iInf_congr fun _ ↦ ker_mkQ _

variable {F} [IsNoetherianRing K] (ha : ∀ i, Antitone (F i))
    (hf : ∀ i s, Module.Finite K ((F i s).Subquotient (F i (s + 1))))

include ha hf in
/-- Finite generation propagates to all tighter bounds. -/
theorem finite_filtrationDiagonal_of_le [Finite ι] {l c : ι → ℤ} (h : l ≤ c)
    (hs : Function.Surjective (filtrationDiagonal F l))
    (hl : Module.Finite K (intersectionStep F l)) :
    Module.Finite K (intersectionStep F c) ∧
      Module.Finite K ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) := by
  have ht (i : ι) := finite_filtrationInterval (ha i) (hf i) (h i)
  exact ⟨Module.Finite.of_injective _ (inclusion_injective (antitone_intersectionStep F ha h)),
    finite_cokernel_pi_mkQ (fun i ↦ F i (l i)) (fun i ↦ F i (c i)) (fun i ↦ ha i (h i)) hs⟩

include ha hf in
/-- Moving to looser bounds preserves finite generation of the kernel.
No exhaustivity assumption is needed in this direction. -/
theorem finite_intersectionStep_of_le [Finite ι] {l c : ι → ℤ} (h : l ≤ c)
    (hc : Module.Finite K (intersectionStep F c)) :
    Module.Finite K (intersectionStep F l) := by
  rw [intersectionStep_def] at hc ⊢
  have ht (i : ι) := finite_filtrationInterval (ha i) (hf i) (h i)
  exact finite_iInf_of_subquotient (fun i ↦ F i (l i)) (fun i ↦ F i (c i))
    (fun i ↦ ha i (h i))

end

variable {ι K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    {F : ι → ℤ → Submodule K M} (ha : ∀ i, Antitone (F i))
    (hf : ∀ i s, Module.Finite K ((F i s).Subquotient (F i (s + 1))))
    {d : ι → ℕ} (hd : ∀ i s, finrank K ((F i s).Subquotient (F i (s + 1))) = d i)

include ha hf hd in
/-- Moving from a surjective lower bound to any tighter tuple costs the
sum of the interval dimensions, whether or not the new diagonal is onto. -/
theorem index_filtrationDiagonal_of_le [Fintype ι] {l c : ι → ℤ} (h : l ≤ c)
    (hs : Function.Surjective (filtrationDiagonal F l))
    (hl : Module.Finite K (intersectionStep F l)) :
    (filtrationDiagonal F c).index = (finrank K (intersectionStep F l) : ℤ) -
      ∑ i, (c i - l i) * (d i : ℤ) := by
  rw [intersectionStep_def] at hl ⊢
  have ht (i : ι) := finite_filtrationInterval (ha i) (hf i) (h i)
  rw [filtrationDiagonal, index_pi_mkQ (fun i ↦ F i (l i)) (fun i ↦ F i (c i))
    (fun i ↦ ha i (h i)) hs]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ ↦
    finrank_filtrationInterval (ha i) (hf i) (d i) (hd i) (h i))

variable [Fintype ι] {e : ℤ}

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
    rw [index_filtrationDiagonal_of_le ha hf hd (c := 0) (fun _ ↦ by simp)
      hs hn, sub_eq_iff_eq_add, Finset.mul_sum]
    simp
  constructor
  · rintro ⟨h0, hc, hi⟩
    obtain ⟨n, hs⟩ := exists_surjective_pi_mkQ ha hex 0
    have hn := finite_intersectionStep_of_le ha hf
      (show (fun _ ↦ -(n : ℤ)) ≤ (0 : ι → ℤ) from fun _ ↦ by simp) h0
    exact ⟨n, hs, hn, (he n hs hn).mp hi⟩
  · rintro ⟨n, hs, hn, hi⟩
    obtain ⟨h0, hc⟩ := finite_filtrationDiagonal_of_le ha hf
      (show (fun _ ↦ -(n : ℤ)) ≤ (0 : ι → ℤ) from fun _ ↦ by simp) hs hn
    exact ⟨h0, hc, (he n hs hn).mpr hi⟩

include ha hf hd in
/-- A single surjective bound with finite kernel gives finite kernel and
cokernel at every tuple. The index varies by the sum of the signed changes
of the bounds weighted by the grade dimensions. -/
theorem index_filtrationDiagonal {b : ι → ℤ}
    (hs : Function.Surjective (filtrationDiagonal F b))
    (hb : Module.Finite K (intersectionStep F b)) (c : ι → ℤ) :
    Module.Finite K (intersectionStep F c) ∧
      Module.Finite K ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) ∧
      (filtrationDiagonal F c).index = (filtrationDiagonal F b).index -
        ∑ i, (c i - b i) * (d i : ℤ) := by
  let l := b ⊓ c
  have hl : l ≤ b := inf_le_left
  have hc : l ≤ c := inf_le_right
  have ht := finite_intersectionStep_of_le ha hf hl hb
  have hu : Function.Surjective (filtrationDiagonal F l) :=
    surjective_pi_mkQ_of_le (fun i ↦ F i (l i)) (fun i ↦ F i (b i)) (fun i ↦ ha i (hl i)) hs
  obtain ⟨hk, hq⟩ := finite_filtrationDiagonal_of_le ha hf hc hu ht
  refine ⟨hk, hq, ?_⟩
  rw [index_filtrationDiagonal_of_le ha hf hd hc hu ht,
    index_filtrationDiagonal_of_le ha hf hd hl hu ht, sub_sub, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul]
  congr 1
  omega

end Submodule
