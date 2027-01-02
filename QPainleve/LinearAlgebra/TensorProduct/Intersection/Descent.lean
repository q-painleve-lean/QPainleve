/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import QPainleve.RingTheory.Flat.ProjectiveDescent
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-! # Faithfully flat descent for finite intersections of submodules -/

public section

open Module TensorProduct

namespace Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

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
