/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction
public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal
public import QPainleve.LinearAlgebra.TensorProduct.Subquotient
public import TauCeti.RingTheory.Pure.Basic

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
    {P Q : ι → Submodule R M} (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ))

include hs in
/-- Surjectivity with flat target makes the intersection a pure submodule. -/
theorem isPure_iInf_of_surjective_pi_mkQ [Module.Flat R (∀ i, M ⧸ P i)] :
    (⨅ i, P i).subtype.IsPure := by
  refine isPure_of_exact_of_flat (injective_subtype _) ?_ hs
  rw [LinearMap.exact_iff, ker_pi, range_subtype]
  exact iInf_congr fun _ ↦ ker_mkQ _

variable [Finite ι] (S : Type*) [Ring S] [Algebra R S]

local notation "L" => (⨅ i, P i)

/-- The tensor of the lower intersection is the recomputed intersection
as soon as this tensor embeds and the diagonal is surjective. -/
def iInfEquivOfSurjective (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ))
    (hi : Function.Injective ((L).subtype.lTensor S)) :
    S ⊗[R] ↥L ≃ₗ[S] ↥(⨅ i, (P i).baseChange S) :=
  ((L).baseChangeEquivOfInjective hi).trans
    (LinearEquiv.ofEq _ _ (baseChange_iInf_of_surjective_pi_mkQ S P hs))

@[simp] theorem iInfEquivOfSurjective_tmul (hi : Function.Injective ((L).subtype.lTensor S))
    (s : S) (x : ↥L) : (iInfEquivOfSurjective S hs hi (s ⊗ₜ[R] x)).val = s ⊗ₜ[R] x.val := by
  simp [iInfEquivOfSurjective]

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
theorem piBaseChangeEquiv_comp_restriction (hi : Function.Injective ((L).subtype.lTensor S)) :
    (piBaseChangeEquiv S h hp).toLinearMap ∘ₗ (restriction P Q).baseChange S =
      restriction (fun i ↦ (P i).baseChange S) (fun i ↦ (Q i).baseChange S) ∘ₗ
        (iInfEquivOfSurjective S hs hi).toLinearMap := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [_root_.map_add, _root_.map_add, hx, hy]
  | tmul a x =>
    funext i
    simp [baseChangeSubquotientEquiv_tmul_mk]

end Subquotient

end Submodule
