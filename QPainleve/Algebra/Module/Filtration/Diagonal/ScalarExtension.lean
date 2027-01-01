/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Intersection.Span
public import QPainleve.LinearAlgebra.TensorProduct.Subquotient.Span
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Sequence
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
  rw [intersectionStep_def, intersectionStep_def, hf.span_image_iInf_eq_iff]
  rw [filtrationDiagonal_def] at h
  exact baseChange_iInf_of_flat_cokernel_pi_mkQ S _

/-- Under surjectivity, imposing the extended bounds separately gives
the scalar span of the old simultaneous bound. -/
theorem span_image_intersectionStep (hs : Surjective (filtrationDiagonal P c)) :
    span S (f '' (intersectionStep P c : Set M)) =
      intersectionStep (fun i n ↦ span S (f '' P i n)) c := by
  have : Module.Flat R ((∀ i, M ⧸ P i (c i)) ⧸ LinearMap.range (filtrationDiagonal P c)) := by
    rw [LinearMap.range_eq_top.mpr hs]
    infer_instance
  exact hf.span_image_intersectionStep_of_flat_cokernel

/-- The subquotient of two simultaneous bounds extends to the subquotient
of their image spans, even for crossing cuts. Flatness of principal parts
is needed only at the numerator. -/
theorem toSpanSubquotient_intersectionStep (ha : ∀ i, Antitone (P i))
    (hs : Surjective (filtrationDiagonal P (c ⊔ l)))
    [Module.Flat R (∀ i, M ⧸ P i (c i))] :
    IsBaseChange S (toSpanSubquotient S f (intersectionStep P c) (intersectionStep P l)) := by
  have hd {a : ι → ℤ} (h : a ≤ c ⊔ l) : Surjective (filtrationDiagonal P a) := by
    rw [filtrationDiagonal_def] at hs ⊢
    exact Subquotient.surjective_pi_mkQ_of_le _ _ (fun i ↦ ha i (h i)) hs
  have hc := hd (a := c) le_sup_left
  have hl := hd (a := l) le_sup_right
  have hi : Injective ((intersectionStep P c).subtype.lTensor S) := by
    rw [intersectionStep_def]
    rw [filtrationDiagonal_def] at hc
    exact (isPure_iInf_of_surjective_pi_mkQ (P := fun i ↦ P i (c i)) hc).lTensor_injective S
  rw [hf.toSpanSubquotient_iff _ _ hi, intersectionStep_inf ha,
    hf.span_image_intersectionStep hc, hf.span_image_intersectionStep hl,
    hf.span_image_intersectionStep hs]
  exact intersectionStep_inf (fun i _ _ h ↦ span_mono (Set.image_mono (ha i h))) c l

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
  have he : Exact (intersectionStep P d).subtype (filtrationDiagonal P d) := by
    rw [LinearMap.exact_iff, ker_filtrationDiagonal, range_subtype]
  have hi := LinearMap.isPure_of_exact_of_flat (intersectionStep P d).subtype_injective he hs
  rw [← ker_filtrationDiagonal, filtrationDiagonal_def]
  rw [filtrationDiagonal_def] at he hs
  have : Module.Flat R ((∀ i, M ⧸ P i (d i)) ⧸
      LinearMap.range (LinearMap.pi fun i ↦ (P i (d i)).mkQ)) := by
    rw [LinearMap.range_eq_top.mpr hs]
    infer_instance
  let e := he.piMkQKerBaseChangeEquiv S (hi.lTensor_injective S)
  exact ⟨surjective_pi_mkQ_baseChange S _ hs, Module.Finite.equiv e, Projective.of_equiv e⟩

end Submodule
