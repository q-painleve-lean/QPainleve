/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Exact
public import TauCeti.RingTheory.TensorProduct.Finite
import TauCeti.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Additivity of rank after base change

Right exactness survives arbitrary base change. When the first map
stays injective, the new sequence is short exact.
Over an algebra satisfying the strong rank condition and rank-nullity, the
ranks of the two ends add to the rank of the middle module.
-/

public section

open Module TensorProduct

namespace LinearMap

universe b v

variable {R A P : Type*} {B : Type b} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup P] [Module R P]

/-- Ranks add in a right exact sequence whose first map becomes injective
after scalar extension. Only the extended middle term needs to be finite. -/
theorem finrank_baseChange_add_of_exact
    {f : A →ₗ[R] B} {g : B →ₗ[R] P} (he : Function.Exact f g) (hs : Function.Surjective g)
    (K : Type v) [Ring K] [StrongRankCondition K] [HasRankNullity.{max b v} K] [Algebra R K]
    [Module.Finite K (K ⊗[R] B)] (hf : Function.Injective (f.lTensor K)) :
    finrank K (K ⊗[R] P) + finrank K (K ⊗[R] A) = finrank K (K ⊗[R] B) := by
  have he' : Function.Exact (f.baseChange K) (g.baseChange K) := by
    rw [baseChange_eq_lTensor, baseChange_eq_lTensor]
    exact lTensor_exact K he hs
  exact (add_comm _ _).trans (he'.finrank_eq_add hf (baseChange_surjective K hs)).symm

/-- In a split short exact sequence with finite projective middle term the
quotient is finite projective. Ranks add after base change to any algebra
satisfying the strong rank condition and rank-nullity. -/
theorem finite_projective_of_split_exact [Module.Finite R B] [Module.Projective R B]
    {f : A →ₗ[R] B} {g : B →ₗ[R] P} (he : Function.Exact f g) (hs : Function.Surjective g)
    (hl : ∃ t, t ∘ₗ f = LinearMap.id) :
    Module.Finite R P ∧ Module.Projective R P ∧
      ∀ (K : Type v) [Ring K] [StrongRankCondition K] [HasRankNullity.{max b v} K] [Algebra R K],
        finrank K (K ⊗[R] P) + finrank K (K ⊗[R] A) = finrank K (K ⊗[R] B) := by
  obtain ⟨t, ht⟩ := hl
  have hr := (he.split_tfae (injective_of_comp_eq_id _ _ ht) hs).out 2 1
  obtain ⟨s, hsg⟩ := hr.mp ⟨t, ht⟩
  refine ⟨Module.Finite.of_surjective _ hs, Module.Projective.of_split _ _ hsg, fun K _ _ _ _ ↦ ?_⟩
  apply finrank_baseChange_add_of_exact he hs
  rw [← baseChange_eq_lTensor]
  exact (baseChange_leftInverse (A := K) ht).injective

end LinearMap
