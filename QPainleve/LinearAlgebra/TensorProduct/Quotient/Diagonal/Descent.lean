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

variable {ι R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

/-- A surjective diagonal with finite projective kernel descends along a
faithfully flat comparison, even if the individual quotients are not flat.
Only the submodules at the specified cut enter the comparison. -/
theorem surjective_finite_projective_pi_mkQ_of_baseChange [Finite ι] [Module.FaithfullyFlat R S]
    (e : S ⊗[R] M ≃ₗ[S] N) {P : ι → Submodule R M} {Q : ι → Submodule S N}
    (he : ∀ i, (P i).baseChange S = (Q i).comap e.toLinearMap)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (Q i).mkQ))
    [Module.Finite S ↥(⨅ i, Q i)] [Projective S ↥(⨅ i, Q i)] :
    Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ) ∧
      Module.Finite R ↥(⨅ i, P i) ∧ Projective R ↥(⨅ i, P i) := by
  constructor
  · have hs' : Function.Surjective (LinearMap.pi fun i ↦ ((P i).baseChange S).mkQ) := by
      refine (congrArg (fun U : ι → Submodule S (S ⊗[R] M) ↦
        Function.Surjective (LinearMap.pi fun i ↦ (U i).mkQ)) (funext he)).mpr ?_
      exact (surjective_pi_mkQ_comap_iff_of_surjective Q (f := e.toLinearMap) e.surjective).mpr hs
    rw [← piQuotientBaseChange_comp] at hs'
    apply (LinearMap.baseChange_surjective_iff (A := S) (f := LinearMap.pi fun i ↦ (P i).mkQ)).mp
    exact (EquivLike.comp_surjective _ (piQuotientBaseChange S P)).mp hs'
  · have hi : (⨅ i, P i).baseChange S = (⨅ i, Q i).comap e.toLinearMap := by
      rw [baseChange_iInf_of_flat, comap_iInf]
      exact iInf_congr he
    let a := ((toBaseChange.toLinearEquiv S (⨅ i, P i)).trans
      (LinearEquiv.ofEq _ _ hi)).trans (e.ofSubmodule' (⨅ i, Q i))
    have := Module.Finite.equiv a.symm
    have := Projective.of_equiv a.symm
    exact Module.finite_projective_of_baseChange (R := R) (S := S)

end Submodule
