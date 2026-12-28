/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic

/-! # The kernel and splitting of simultaneous restriction -/

public section

namespace Submodule.Subquotient

open LinearMap Module

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] (P Q : ι → Submodule R M)

local notation "L" => (⨅ i, P i)
local notation "U" => (⨅ i, Q i)

/-- The denominator intersection is the kernel of restriction. -/
theorem exact_inclusion_restriction (h : Q ≤ P) :
    Function.Exact (inclusion (iInf_mono h)) (restriction P Q) := by
  rw [LinearMap.exact_iff, ker_restriction, range_inclusion]

/-- A surjective diagonal at the tighter bound gives all the new
interval classes simultaneously, for an arbitrary family of bounds. -/
theorem surjective_restriction_of_surjective_pi_mkQ (h : Q ≤ P)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ mkQ (Q i))) :
    Function.Surjective (restriction P Q) :=
  (surjective_restriction_iff P Q).mpr
    ((surjective_pi_mkQ_iff P Q h (surjective_pi_mkQ_of_le P Q h hs)).mp hs)

/-- For a projective interval product and surjective restriction, the
larger intersection splits with its old intersection as first factor
and the actual restriction map as second projection. -/
theorem exists_equiv_prod_of_surjective_restriction [Projective R (∀ i, (P i).Subquotient (Q i))]
    (h : Q ≤ P) (hs : Function.Surjective (restriction P Q)) :
    ∃ e : ↥L ≃ₗ[R] ↥U × (∀ i, (P i).Subquotient (Q i)),
      inclusion (iInf_mono h) =
        e.symm.toLinearMap ∘ₗ LinearMap.inl R (↥U) (∀ i, (P i).Subquotient (Q i)) ∧
      restriction P Q = LinearMap.snd R (↥U) (∀ i, (P i).Subquotient (Q i)) ∘ₗ e.toLinearMap :=
  (exact_inclusion_restriction P Q h).exists_linearEquiv_prod_of_projective
    (inclusion_injective _) hs

/-- Finite generation propagates without Noetherian assumptions on the
base or projectivity of the factors. -/
theorem finite_iInf_of_surjective_restriction [Module.Finite R ↥U]
    [Module.Finite R (∀ i, (P i).Subquotient (Q i))]
    (h : Q ≤ P) (hs : Function.Surjective (restriction P Q)) :
    Module.Finite R ↥L :=
  Module.Finite.of_exact (exact_inclusion_restriction P Q h) hs

/-- Projectivity propagates through a surjective restriction. -/
theorem projective_iInf_of_surjective_restriction [Projective R ↥U]
    [Projective R (∀ i, (P i).Subquotient (Q i))]
    (h : Q ≤ P) (hs : Function.Surjective (restriction P Q)) :
    Projective R ↥L := by
  obtain ⟨e, -, -⟩ := exists_equiv_prod_of_surjective_restriction P Q h hs
  exact Projective.of_equiv e.symm

end Submodule.Subquotient
