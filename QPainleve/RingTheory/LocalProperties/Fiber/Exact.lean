/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LocalProperties.Fiber.Splitting
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.TensorProduct.TensorKer

/-!
# Fiber dimensions and projectivity of a cokernel

A left inverse of the first map in a short exact sequence makes the last term
a summand of the middle term. A finite source and a projective target allow us
to detect the splitting on closed fibers.
-/

public section

open Module TensorProduct

namespace LinearMap

variable {R A B P : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup P] [Module R P]

/-- The fiber dimension of a cokernel when the presentation stays injective after
base change to an arbitrary field. Unlike
`LinearMap.finrank_fiber_quotient_range_add_finrank_fiber`, this does not need
a finite source. -/
theorem finrank_baseChange_quotient_range_add [Module.Finite R B] (f : A →ₗ[R] B)
    (K : Type*) [Field K] [Algebra R K] (hf : Function.Injective (f.lTensor K)) :
    finrank K (K ⊗[R] (B ⧸ range f)) + finrank K (K ⊗[R] A) = finrank K (K ⊗[R] B) := by
  let q := (range f).mkQ
  have he : Function.Exact (f.baseChange K) (q.baseChange K) := by
    rw [baseChange_eq_lTensor, baseChange_eq_lTensor]
    exact lTensor_exact K f.exact_map_mkQ_range (Submodule.mkQ_surjective _)
  have hs : Function.Surjective (q.baseChange K) := by
    rw [baseChange_eq_lTensor]
    exact lTensor_surjective K (Submodule.mkQ_surjective _)
  exact (add_comm _ _).trans (he.finrank_eq_add hf hs).symm

/-- In a split short exact sequence with finite projective middle term the
quotient is finite projective and the dimensions add over every field. -/
theorem finite_projective_of_split_exact [Module.Finite R B] [Module.Projective R B]
    {f : A →ₗ[R] B} {g : B →ₗ[R] P} (he : Function.Exact f g) (hs : Function.Surjective g)
    (hl : ∃ t, t ∘ₗ f = LinearMap.id) :
    Module.Finite R P ∧ Module.Projective R P ∧
      ∀ (K : Type*) [Field K] [Algebra R K],
        finrank K (K ⊗[R] P) + finrank K (K ⊗[R] A) = finrank K (K ⊗[R] B) := by
  obtain ⟨t, ht⟩ := hl
  have hr := (he.split_tfae (injective_of_comp_eq_id _ _ ht) hs).out 2 1
  obtain ⟨s, hsg⟩ := hr.mp ⟨t, ht⟩
  refine ⟨Module.Finite.of_surjective _ hs, Module.Projective.of_split _ _ hsg, fun K _ _ ↦ ?_⟩
  let e := he.linearEquivOfSurjective hs
  rw [← (LinearEquiv.baseChange R K _ _ e).finrank_eq]
  apply finrank_baseChange_quotient_range_add
  apply injective_of_comp_eq_id _ (t.lTensor K)
  rw [← lTensor_comp, ht, lTensor_id]

/-- A map from a finite module to a finite projective module with injective
closed fibers has finite projective cokernel and additive fiber dimensions. -/
theorem finite_projective_quotient_range_of_injective_fibers
    [Module.Finite R A] [Module.Finite R B] [Module.Projective R B] (f : A →ₗ[R] B)
    (hi : ∀ (p : Ideal R) [p.IsMaximal], Function.Injective (f.lTensor p.ResidueField)) :
    Module.Finite R (B ⧸ range f) ∧ Module.Projective R (B ⧸ range f) ∧
      ∀ (K : Type*) [Field K] [Algebra R K],
        finrank K (K ⊗[R] (B ⧸ range f)) + finrank K (K ⊗[R] A) = finrank K (K ⊗[R] B) :=
  finite_projective_of_split_exact f.exact_map_mkQ_range (Submodule.mkQ_surjective _)
    (f.exists_leftInverse_iff_forall_injective_lTensor_residueField.mpr hi)

end LinearMap
