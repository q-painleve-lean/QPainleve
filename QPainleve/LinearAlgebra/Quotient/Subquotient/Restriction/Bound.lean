/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic

/-! # Lifting simultaneous quotient classes with an extra bound -/

public section

namespace Submodule

variable {R A M ι : Type*} [Ring R] [Ring A] [SMul R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- The initial band surjects onto the first-order product exactly when
representatives can be taken simultaneously subject to the extra bound. -/
theorem surjective_restriction_comp_subtype_iff (P : ι → Submodule A M)
    (Q : ι → Submodule A M) (U : Submodule R M) (h : Q ≤ P) :
    Function.Surjective (((Subquotient.restriction P Q).restrictScalars R).comp
      (U.comap ((⨅ i, P i).subtype.restrictScalars R)).subtype) ↔
      ∀ y : ∀ i, P i, ∃ x ∈ U, ∀ i, x - (y i).val ∈ Q i := by
  constructor
  · intro hs y
    obtain ⟨x, hx⟩ := hs (fun i ↦ Quotient.mk (y i))
    refine ⟨x.val.val, x.prop, fun i ↦ ?_⟩
    exact ((Subquotient.mk_eq_mk_iff _ _).mp
      ((Subquotient.restriction_apply P Q x.val i).symm.trans (congrFun hx i)))
  · intro hs y
    choose t ht using fun i ↦ Quotient.mk_surjective _ (y i)
    obtain ⟨x, hx, hq⟩ := hs t
    have hp : x ∈ ⨅ i, P i := (mem_iInf _).mpr fun i ↦
      ((P i).sub_mem_iff_left (t i).prop).mp (h i (hq i))
    refine ⟨⟨⟨x, hp⟩, hx⟩, funext fun i ↦ ?_⟩
    exact (Subquotient.restriction_apply P Q ⟨x, hp⟩ i).trans
      (((Subquotient.mk_eq_mk_iff _ _).mpr (hq i)).trans (ht i))

end Submodule
