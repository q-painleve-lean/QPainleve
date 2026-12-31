/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Intersection
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Simultaneous.Basic
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Recomputing the finite interval after scalar extension

If the lower diagonal is onto with flat target, its kernel stays
embedded and coincides with the intersection of the extended steps.
The restriction map then commutes with scalar extension for embedded
numerators. No injectivity of the extended upper intersection is used.
-/

public noncomputable section

open TensorProduct LinearMap

namespace Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P Q : ι → Submodule R M} [Finite ι] (S : Type*) [Ring S] [Algebra R S]

local notation "L" => (⨅ i, P i)

namespace Subquotient

variable (h : Q ≤ P) (hp : ∀ i, Function.Injective ((P i).subtype.lTensor S))

/-- The extended interval map is the restriction on the recomputed steps. -/
theorem piBaseChangeEquiv_comp_restriction
    (he : (L).baseChange S = ⨅ i, (P i).baseChange S)
    (hi : Function.Injective ((L).subtype.lTensor S)) :
    (piBaseChangeEquiv S h hp).toLinearMap ∘ₗ (restriction P Q).baseChange S =
      restriction (fun i ↦ (P i).baseChange S) (fun i ↦ (Q i).baseChange S) ∘ₗ
        (iInfEquivOfEq S he hi).toLinearMap := by
  apply LinearMap.ext_one_tmul
  intro x
  funext i
  simp [baseChangeSubquotientEquiv_tmul_mk]

/-- The subquotient of recomputed intersections and the product of the
recomputed row intervals identify simultaneous restriction with its scalar
extension. Only the row numerators must remain embedded. -/
theorem piBaseChangeEquiv_comp_simultaneous
    (hl : IndependentLifts P Q) (he : (⨅ i, Q i).baseChange S = ⨅ i, (Q i).baseChange S) :
    (piBaseChangeEquiv S h hp).toLinearMap ∘ₗ (simultaneous P Q).baseChange S =
      simultaneous (fun i ↦ (P i).baseChange S) (fun i ↦ (Q i).baseChange S) ∘ₗ
        (hl.recomputedEquiv S (fun i ↦ h i) (fun i _ ↦ hp i) he).symm.toLinearMap := by
  apply LinearMap.ext_one_tmul
  intro z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  rw [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.comp_apply,
    ← IndependentLifts.recomputedEquiv_mk_tmul hl S (fun i ↦ h i) (fun i _ ↦ hp i) he,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  funext i
  simp [baseChangeSubquotientEquiv_tmul_mk]

/-- At a surjective cut, restriction from any looser cut identifies
the new interval with the product of the row intervals, even when
the submodules are recomputed after arbitrary scalar extension. -/
theorem simultaneous_bijective_baseChange (h : Q ≤ P)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (Q i).mkQ)) :
    Function.Bijective (simultaneous (fun i ↦ (P i).baseChange S)
      (fun i ↦ (Q i).baseChange S)) := by
  refine ⟨simultaneous_injective _ _, ?_⟩
  have he := surjective_pi_mkQ_baseChange S Q hs
  have hl : (fun i ↦ (Q i).baseChange S) ≤ (fun i ↦ (P i).baseChange S) :=
    fun i ↦ baseChange_mono S (h i)
  exact surjective_simultaneous_of_surjective_pi_mkQ _ _ hl he

end Subquotient

end Submodule
