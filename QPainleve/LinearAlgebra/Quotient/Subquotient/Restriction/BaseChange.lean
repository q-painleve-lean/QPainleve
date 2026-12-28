/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Intersection
public import QPainleve.LinearAlgebra.TensorProduct.Pi
public import QPainleve.LinearAlgebra.TensorProduct.Subquotient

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

/-- The tensor of a finite product of intervals is the product of the
recomputed intervals. -/
def piBaseChangeEquiv (h : Q ≤ P) (hp : ∀ i, Function.Injective ((P i).subtype.lTensor S)) :
    S ⊗[R] (∀ i, (P i).Subquotient (Q i)) ≃ₗ[S]
      ∀ i, ((P i).baseChange S).Subquotient ((Q i).baseChange S) :=
  (piRightBaseChange R S _).trans
    (LinearEquiv.piCongrRight fun i ↦ baseChangeSubquotientEquiv (hp i) (Or.inl (h i)))

@[simp] theorem piBaseChangeEquiv_tmul (s : S) (x : ∀ i, (P i).Subquotient (Q i)) (i : ι) :
    piBaseChangeEquiv S h hp (s ⊗ₜ[R] x) i =
      baseChangeSubquotientEquiv (hp i) (Or.inl (h i)) (s ⊗ₜ[R] x i) := by
  simp [piBaseChangeEquiv]

/-- The extended interval map is the restriction on the recomputed steps. -/
theorem piBaseChangeEquiv_comp_restriction
    (he : (L).baseChange S = ⨅ i, (P i).baseChange S)
    (hi : Function.Injective ((L).subtype.lTensor S)) :
    (piBaseChangeEquiv S h hp).toLinearMap ∘ₗ (restriction P Q).baseChange S =
      restriction (fun i ↦ (P i).baseChange S) (fun i ↦ (Q i).baseChange S) ∘ₗ
        (iInfEquivOfEq S he hi).toLinearMap := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [_root_.map_add, _root_.map_add, hx, hy]
  | tmul a x =>
    funext i
    simp [baseChangeSubquotientEquiv_tmul_mk]

end Subquotient

end Submodule
