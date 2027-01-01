/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Intersection.Span
public import QPainleve.LinearAlgebra.TensorProduct.Subquotient.Span
import QPainleve.RingTheory.Pure.Basic

/-! # Scalar extension of simultaneous filtration intervals

A single surjective diagonal at the pointwise maximum of two cuts
controls all three intersections involved in their subquotient.
The two cuts need not be comparable.
-/

public section

open Function Submodule

namespace IsBaseChange

variable {ι R S M W : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W] [Module S W]
    [IsScalarTower R S W] {f : M →ₗ[R] W} (hf : IsBaseChange S f)
    {P : ι → ℤ → Submodule R M} {c l : ι → ℤ} [Finite ι]

include hf

/-- A flat diagonal cokernel suffices for simultaneous bounds to commute
with scalar extension, even at a cut where the diagonal is not onto. -/
theorem span_image_intersectionStep_of_flat_cokernel
    [h : Module.Flat R ((∀ i, M ⧸ P i (c i)) ⧸ LinearMap.range (filtrationDiagonal P c))] :
    span S (f '' (intersectionStep P c : Set M)) =
      intersectionStep (fun i n ↦ span S (f '' P i n)) c := by
  rw [intersectionStep_def, intersectionStep_def]
  rw [filtrationDiagonal_def] at h
  exact hf.span_image_iInf_of_flat_cokernel_pi_mkQ _

/-- Under surjectivity, imposing the extended bounds separately gives
the scalar span of the old simultaneous bound. -/
theorem span_image_intersectionStep (hs : Surjective (filtrationDiagonal P c)) :
    span S (f '' (intersectionStep P c : Set M)) =
      intersectionStep (fun i n ↦ span S (f '' P i n)) c := by
  rw [intersectionStep_def, intersectionStep_def]
  rw [filtrationDiagonal_def] at hs
  exact hf.span_image_iInf_of_surjective_pi_mkQ _ hs

/-- For crossing cuts, it suffices to compare each pair of endpoints with
its tighter bound. No order assumption outside those endpoints is needed. -/
theorem toSpanSubquotient_intersectionStep_of_injective
    (he : ∀ i, P i ((c ⊔ l) i) = P i (c i) ⊓ P i (l i))
    (hs : Surjective (filtrationDiagonal P (c ⊔ l)))
    (hi : Injective ((intersectionStep P c).subtype.lTensor S)) :
    IsBaseChange S (toSpanSubquotient S f (intersectionStep P c) (intersectionStep P l)) := by
  rw [intersectionStep_def, intersectionStep_def]
  rw [intersectionStep_def] at hi
  rw [filtrationDiagonal_def] at hs
  have hs' := Subquotient.surjective_pi_mkQ_of_le (fun i ↦ P i (c i) ⊓ P i (l i))
    (fun i ↦ P i ((c ⊔ l) i)) (fun i ↦ (he i).le) hs
  apply hf.toSpanSubquotient_iInf_of_injective _ _ hs' hi
  intro i
  rw [← he]
  rcases le_total (c i) (l i) with h | h
  · have hi := he i
    rw [Pi.sup_apply, sup_eq_right.mpr h] at hi ⊢
    exact inf_eq_right.mpr (span_mono (Set.image_mono
      (show P i (l i) ≤ P i (c i) from inf_eq_right.mp hi.symm)))
  · have hi := he i
    rw [Pi.sup_apply, sup_eq_left.mpr h] at hi ⊢
    exact inf_eq_left.mpr (span_mono (Set.image_mono
      (show P i (c i) ≤ P i (l i) from inf_eq_left.mp hi.symm)))

/-- Flat principal parts at the first cut suffice for the interval comparison. -/
theorem toSpanSubquotient_intersectionStep
    (he : ∀ i, P i ((c ⊔ l) i) = P i (c i) ⊓ P i (l i))
    (hs : Surjective (filtrationDiagonal P (c ⊔ l)))
    [Module.Flat R (∀ i, M ⧸ P i (c i))] :
    IsBaseChange S (toSpanSubquotient S f (intersectionStep P c) (intersectionStep P l)) := by
  apply hf.toSpanSubquotient_intersectionStep_of_injective he hs
  rw [intersectionStep_def]
  rw [filtrationDiagonal_def] at hs
  have hc := Subquotient.surjective_pi_mkQ_of_le (fun i ↦ P i (c i))
    (fun i ↦ P i ((c ⊔ l) i)) (fun i ↦ (he i).le.trans inf_le_left) hs
  exact (isPure_iInf_of_surjective_pi_mkQ hc).lTensor_injective S

end IsBaseChange

namespace Submodule

open Module

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Type*) [Ring S] [Algebra R S]

attribute [local instance] Submodule.extendedGroup

/-- A cut with surjective diagonal and flat principal parts remains
surjective, with its finite projective kernel, after scalar extension to
any coefficient algebra, including noncommutative algebras. -/
theorem finite_projective_intersectionStep_baseChange [Finite ι]
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (hs : Surjective (filtrationDiagonal P d))
    [Module.Flat R (∀ i, M ⧸ P i (d i))]
    [hf : Module.Finite R (intersectionStep P d)] [hp : Projective R (intersectionStep P d)] :
    let G i n := (P i n).baseChange S
    Surjective (filtrationDiagonal G d) ∧
      Module.Finite S (intersectionStep G d) ∧ Projective S (intersectionStep G d) := by
  dsimp only
  rw [intersectionStep_def] at hf hp ⊢
  rw [filtrationDiagonal_def] at hs ⊢
  exact finite_projective_iInf_baseChange S _ hs

end Submodule
