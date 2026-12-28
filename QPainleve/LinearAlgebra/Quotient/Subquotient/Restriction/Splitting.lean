/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic

/-! # Projectivity along a surjective simultaneous restriction -/

public section

namespace Submodule.Subquotient

open LinearMap Module

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] (P Q : ι → Submodule R M)

local notation "L" => (⨅ i, P i)
local notation "U" => (⨅ i, Q i)

/-- Projectivity propagates through a surjective restriction. -/
theorem projective_iInf_of_surjective_restriction [Projective R ↥U]
    [Projective R (∀ i, (P i).Subquotient (Q i))]
    (h : Q ≤ P) (hs : Function.Surjective (restriction P Q)) :
    Projective R ↥L := by
  obtain ⟨e, -, -⟩ := (exact_inclusion_restriction P Q h).exists_linearEquiv_prod_of_projective
    (inclusion_injective _) hs
  exact Projective.of_equiv e.symm

end Submodule.Subquotient
