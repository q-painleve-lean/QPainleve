/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.Diagonal.Cokernel
import QPainleve.Algebra.Module.Filtration.Grade.Interval

/-! # Finiteness of diagonal kernels and cokernels -/

public section

namespace Submodule

open Subquotient

section

variable {ι K M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]
    {F : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (F i))

include ha in
/-- A Noetherian reference intersection has finitely generated tighter intersections. -/
theorem finite_intersectionStep_of_ge {l c : ι → ℤ} (h : l ≤ c)
    [IsNoetherian K (intersectionStep F l)] : Module.Finite K (intersectionStep F c) :=
  Module.Finite.of_injective _ (inclusion_injective (antitone_intersectionStep F ha h))

end

section

variable {ι K M : Type*} [Ring K] [AddCommGroup M] [Module K M]
    {F : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (F i))

include ha in
/-- Moving a Noetherian intersection to another cut needs Noetherian grades
only where the new cut relaxes the old bound. -/
theorem isNoetherian_intersectionStep_of_grades [Finite ι] {b c : ι → ℤ}
    (hb : IsNoetherian K (intersectionStep F b))
    (hf : ∀ i n, c i ≤ n → n < b i → IsNoetherian K ((F i n).Subquotient (F i (n + 1)))) :
    IsNoetherian K (intersectionStep F c) := by
  let l := b ⊓ c
  have hi (i) : IsNoetherian K ((F i (l i)).Subquotient (F i (b i))) := by
    apply isNoetherian_filtrationInterval (fun _ _ _ ↦ ha i (by omega)) inf_le_left
    intro n hn hnb
    exact hf i n (by change min (b i) (c i) ≤ n at hn; omega) hnb
  have hl : IsNoetherian K (intersectionStep F l) := by
    apply (isNoetherian_iff_submodule_quotient
      ((intersectionStep F b).comap (intersectionStep F l).subtype)).mpr
    refine ⟨isNoetherian_of_linearEquiv (comapSubtypeEquivOfLe
      (antitone_intersectionStep F ha (show l ≤ b from inf_le_left))).symm, ?_⟩
    rw [intersectionStep_def, intersectionStep_def]
    exact isNoetherian_of_injective _ (Subquotient.simultaneous_injective
      (fun i ↦ F i (l i)) (fun i ↦ F i (b i)))
  exact isNoetherian_of_injective _ (inclusion_injective
    (antitone_intersectionStep F ha (show l ≤ c from inf_le_right)))

include ha in
/-- Finite cokernel propagates to tighter bounds with finite coordinate intervals. -/
theorem finite_cokernel_filtrationDiagonal_of_le [Finite ι] {l c : ι → ℤ} (h : l ≤ c)
    (ht : ∀ i, Module.Finite K ((F i (l i)).Subquotient (F i (c i))))
    (hq : Module.Finite K ((∀ i, M ⧸ F i (l i)) ⧸ LinearMap.range (filtrationDiagonal F l))) :
    Module.Finite K ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) := by
  rw [filtrationDiagonal_def] at hq ⊢
  exact finite_cokernel_pi_mkQ (fun i ↦ F i (l i)) (fun i ↦ F i (c i)) (fun i ↦ ha i (h i)) hq

include ha in
/-- A finite diagonal cokernel at one cut stays finite at any other cut.
Only the grades between each old bound and a strictly tighter new bound
need to be finite. -/
theorem finite_cokernel_filtrationDiagonal_of_grades [Finite ι] {b c : ι → ℤ}
    (hb : Module.Finite K ((∀ i, M ⧸ F i (b i)) ⧸ LinearMap.range (filtrationDiagonal F b)))
    (hf : ∀ i n, b i ≤ n → n < c i → Module.Finite K ((F i n).Subquotient (F i (n + 1)))) :
    Module.Finite K ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) := by
  have he : b ≤ b ⊔ c := le_sup_left
  have := finite_cokernel_filtrationDiagonal_of_le ha he (fun i ↦
    finite_filtrationInterval (F := F i) (fun _ _ _ ↦ ha i (by omega)) (he i)
      (fun n hn hnc ↦ hf i n hn (by change n < max (b i) (c i) at hnc; omega))) hb
  exact Module.Finite.of_surjective _ (surjective_filtrationDiagonalCokernelMap ha
    (show c ≤ b ⊔ c from le_sup_right))

include ha in
/-- Moving to looser bounds preserves finite generation of the kernel
when the comparison intervals are Noetherian. -/
theorem finite_intersectionStep_of_le [Finite ι] {l c : ι → ℤ} (h : l ≤ c)
    (hn : ∀ i, IsNoetherian K ((F i (l i)).Subquotient (F i (c i))))
    (hc : Module.Finite K (intersectionStep F c)) :
    Module.Finite K (intersectionStep F l) := by
  rw [intersectionStep_def] at hc ⊢
  apply finite_iInf_of_subquotient (fun i ↦ F i (l i)) (fun i ↦ F i (c i))
  rwa [inf_eq_right.mpr (iInf_mono (fun i ↦ ha i (h i)))]

end

section

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Finite ι]
    {F : ι → ℤ → Submodule R M} {l c : ι → ℤ}
    (ha : ∀ i j, l i ≤ j → j < c i → F i (j + 1) ≤ F i j) (h : l ≤ c)
    (hs : Function.Surjective (filtrationDiagonal F c))

include ha h hs

/-- A finite intersection remains finite after adjoining a finite band
of finite grades, even over a non-Noetherian ring. -/
theorem finite_intersectionStep_of_surjective
    (hc : Module.Finite R (intersectionStep F c))
    (hf : ∀ i, ∀ j ∈ Set.Ico (l i) (c i), Module.Finite R
      ((F i j).Subquotient (F i (j + 1)))) :
    Module.Finite R (intersectionStep F l) := by
  rw [filtrationDiagonal_def] at hs
  have ht (i : ι) := finite_filtrationInterval (R := R)
    (ha i) (h i) (fun j hj hk ↦ hf i j ⟨hj, hk⟩)
  rw [intersectionStep_def] at hc ⊢
  have hl (i : ι) := filtrationInterval_le_of_steps (ha i) (h i)
  exact finite_iInf_of_surjective_restriction _ _ hl
    (surjective_restriction_of_surjective_pi_mkQ _ _ hl hs)

end

variable {ι A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    {P : ι → ℤ → Submodule A M} {c l : ι → ℤ}
    (ha : ∀ i j, c i ≤ j → j < l i → P i (j + 1) ≤ P i j)
    (hr : ∀ i, l i ≤ c i → P i (c i) ≤ P i (l i))

variable [Finite ι] (hl : IndependentLifts (fun i ↦ P i (c i)) (fun i ↦ P i (l i)))

include ha hr hl

/-- Only the grades crossed in the increasing direction need be finite. -/
theorem finite_intersectionStep_subquotient {R : Type*} [Ring R] [SMul R A]
    [Module R M] [IsScalarTower R A M]
    (hf : ∀ i, ∀ j ∈ Set.Ico (c i) (l i), Module.Finite R
      ((P i j).Subquotient (P i (j + 1)))) :
    Module.Finite R ((intersectionStep P c).Subquotient (intersectionStep P l)) := by
  have h i := finite_filtrationInterval_of_reverse_le (ha i) (hr i) (hf i)
  rw [intersectionStep_def, intersectionStep_def]
  exact Module.Finite.equiv ((simultaneousEquiv _ _ hl).restrictScalars R).symm

end Submodule
