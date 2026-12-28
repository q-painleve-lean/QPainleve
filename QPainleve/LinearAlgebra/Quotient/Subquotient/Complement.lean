/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.Algebra.Module.Projective
import TauCeti.Algebra.Module.Projective.Complement
import Mathlib.LinearAlgebra.Projection

/-! # Splitting off a projective interval inside the ambient module -/

public section

namespace Submodule

open Module

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Lift a projective interval to a relative complement in the ambient module. -/
theorem exists_disjoint_sup_of_projective_subquotient {P Q : Submodule R M} (h : Q ≤ P)
    [Projective R (P.Subquotient Q)] :
    ∃ G : Submodule R M, P = Q ⊔ G ∧ Disjoint Q G ∧ Nonempty (P.Subquotient Q ≃ₗ[R] G) := by
  obtain ⟨C, hC⟩ := (Q.comap P.subtype).isComplemented_of_projective_quotient
  have he : (Q.comap P.subtype).map P.subtype = Q := by
    rw [map_comap_subtype, inf_eq_right.mpr h]
  refine ⟨C.map P.subtype, ?_, ?_, ⟨(quotientEquivOfIsCompl _ _ hC).trans
    (equivMapOfInjective _ P.subtype_injective _)⟩⟩
  · have hh := congrArg (map P.subtype) hC.sup_eq_top
    rwa [map_sup, he, map_top, range_subtype, eq_comm] at hh
  · exact he ▸ disjoint_map P.subtype_injective hC.disjoint

end Submodule
