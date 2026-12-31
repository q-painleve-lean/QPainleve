/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic
import QPainleve.LinearAlgebra.Pi.Projection

/-! # Splitting off the quotient intervals on a selected set of rows -/

public section

namespace Submodule.Subquotient

open Module LinearMap

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P Q : ι → Submodule R M} {s : Set ι}

/-- A split presentation for the tighter intersection, using just the
rows where the bound changes. The first inclusion and the second
projection are the canonical maps, independently of the splitting. -/
theorem exists_linearEquiv_prod_restriction (h : Q ≤ P) (hs : ∀ i ∉ s, P i ≤ Q i)
    [Projective R (∀ i : s, (P i).Subquotient (Q i))]
    (hr : Function.Surjective (restriction P Q)) :
    ∃ e : ↥(⨅ i, P i) ≃ₗ[R] ↥(⨅ i, Q i) × (∀ i : s, (P i).Subquotient (Q i)),
      (∀ x, (e.symm (x, 0)).val = x.val) ∧
      ∀ x (i : s), (e x).2 i = restriction P Q x i := by
  let a := LinearEquiv.piRestrictSetOfSubsingleton R (fun i ↦ (P i).Subquotient (Q i))
    (s := s) fun i hi ↦ Subquotient.subsingleton_iff.mpr (hs i hi)
  have he : Function.Exact (inclusion (iInf_mono h)) (a.toLinearMap ∘ₗ restriction P Q) := by
    rw [LinearMap.exact_iff, ker_comp_of_ker_eq_bot _ (LinearEquiv.ker a)]
    exact LinearMap.exact_iff.mp (exact_inclusion_restriction P Q h)
  obtain ⟨e, hi, hp⟩ := he.exists_linearEquiv_prod_of_projective
    (inclusion_injective _) (a.surjective.comp hr)
  refine ⟨e, fun x ↦ ?_, fun x i ↦ ?_⟩
  · exact congrArg Subtype.val (LinearMap.congr_fun hi.symm x)
  · change (LinearMap.snd _ _ _ ∘ₗ e.toLinearMap) x i = _
    rw [← hp, comp_apply, LinearEquiv.coe_toLinearMap]
    exact LinearEquiv.piRestrictSetOfSubsingleton_apply ..

end Submodule.Subquotient
