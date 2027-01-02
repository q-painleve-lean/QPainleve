/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import QPainleve.RingTheory.Flat.ProjectiveDescent
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
import QPainleve.LinearAlgebra.Quotient.Pi.Basic

/-! # Faithfully flat detection of a surjective cut with finite projective kernel -/

public section

open Module TensorProduct

namespace Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Surjectivity of a finite family of quotient tests can be tested after faithfully flat
scalar extension, even if the individual quotients are not flat. -/
@[simp] theorem surjective_pi_mkQ_comp_baseChange_iff (S : Type*) [Ring S] [Algebra R S]
    [Finite ι] [Module.FaithfullyFlat R S] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (P : ∀ i, Submodule R (V i)) (g : ∀ i, M →ₗ[R] V i) :
    Function.Surjective (LinearMap.pi fun i ↦ ((P i).baseChange S).mkQ ∘ₗ (g i).baseChange S) ↔
      Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ ∘ₗ g i) := by
  rw [← piQuotientBaseChange_comp_pi_mkQ_comp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    EquivLike.comp_surjective, LinearMap.baseChange_surjective_iff]

/-- Surjectivity of a finite diagonal of quotients can be tested after faithfully flat
scalar extension, even if the individual quotients are not flat. -/
@[simp] theorem surjective_pi_mkQ_baseChange_iff (S : Type*) [Ring S] [Algebra R S]
    [Finite ι] [Module.FaithfullyFlat R S] (P : ι → Submodule R M) :
    Function.Surjective (LinearMap.pi fun i ↦ ((P i).baseChange S).mkQ) ↔
      Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ) := by
  simpa using surjective_pi_mkQ_comp_baseChange_iff S P (fun _ ↦ LinearMap.id)

/-- Surjectivity of a finite diagonal of quotients is detected along a comparison
with a faithfully flat extension whose image spans modulo the intersection. -/
theorem surjective_pi_mkQ_iff_of_baseChange {S N : Type*} [Ring S] [Algebra R S]
    [AddCommGroup N] [Module S N] [Finite ι] [Module.FaithfullyFlat R S]
    {f : S ⊗[R] M →ₗ[S] N} {P : ι → Submodule R M} {Q : ι → Submodule S N}
    (hf : LinearMap.range f ⊔ ⨅ i, Q i = ⊤)
    (he : ∀ i, (P i).baseChange S = (Q i).comap f) :
    Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ) ↔
      Function.Surjective (LinearMap.pi fun i ↦ (Q i).mkQ) := by
  rw [← surjective_pi_mkQ_baseChange_iff S P]
  refine (congrArg (fun U : ι → Submodule S (S ⊗[R] M) ↦
    Function.Surjective (LinearMap.pi fun i ↦ (U i).mkQ)) (funext he)).to_iff.trans ?_
  exact surjective_pi_mkQ_comap_iff Q hf

/-- Finite projectivity of a finite intersection of submodules descends along
a faithfully flat comparison, without any surjectivity assumption on the diagonal. -/
theorem finite_projective_iInf_of_baseChange {S N : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module S N] [Finite ι] [Module.FaithfullyFlat R S]
    (e : S ⊗[R] M ≃ₗ[S] N) {P : ι → Submodule R M} {Q : ι → Submodule S N}
    (he : ∀ i, (P i).baseChange S = (Q i).comap e.toLinearMap)
    [Module.Finite S ↥(⨅ i, Q i)] [Projective S ↥(⨅ i, Q i)] :
    Module.Finite R ↥(⨅ i, P i) ∧ Projective R ↥(⨅ i, P i) := by
  have hi : (⨅ i, P i).baseChange S = (⨅ i, Q i).comap e.toLinearMap := by
    rw [baseChange_iInf_of_flat, comap_iInf]
    exact iInf_congr he
  let a := ((toBaseChange.toLinearEquiv S (⨅ i, P i)).trans
    (LinearEquiv.ofEq _ _ hi)).trans (e.ofSubmodule' (⨅ i, Q i))
  have := Module.Finite.equiv a.symm
  have := Projective.of_equiv a.symm
  exact Module.finite_projective_of_baseChange (R := R) (S := S)

end Submodule
