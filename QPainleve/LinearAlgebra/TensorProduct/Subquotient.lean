/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Subquotient
public import QPainleve.LinearAlgebra.TensorProduct.Pi

/-! # Module structures on subquotients after scalar extension -/

public noncomputable section

namespace Submodule.Subquotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (S : Type*) [Ring S] [Algebra R S]

/-- Specify the canonical quotient module structure when the recomputed grades
occur in a dependent product. -/
scoped instance recomputedGradeModule (P Q : Submodule R M) :
    Module S ((P.baseChange S).Subquotient (Q.baseChange S)) :=
  Submodule.Quotient.module _

open TensorProduct

variable {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] {P Q : ∀ i, Submodule R (V i)}
    (h : Q ≤ P) (hp : ∀ i, Function.Injective ((P i).subtype.lTensor S))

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

end Submodule.Subquotient
