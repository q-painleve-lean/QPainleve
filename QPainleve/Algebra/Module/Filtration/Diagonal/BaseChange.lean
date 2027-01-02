/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Basic
import TauCeti.RingTheory.Flat.Pi
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite

/-! # Scalar extension of a surjective filtration diagonal -/

public section

open Module

namespace Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ} (S : Type*) [Ring S] [Algebra R S]

attribute [local instance] extendedGroup

/-- Flatness of the row quotients at the chosen cut suffices to preserve
surjectivity and finite projectivity of the kernel over any coefficient algebra. -/
theorem surjective_finite_projective_filtrationDiagonal_baseChange_of_flat [Finite ι]
    (hp : ∀ i, Module.Flat R (M ⧸ P i (d i)))
    (hs : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Projective R (intersectionStep P d)] :
    let Q i j := (P i j).baseChange S
    Function.Surjective (filtrationDiagonal Q d) ∧
      Module.Finite S (intersectionStep Q d) ∧ Projective S (intersectionStep Q d) := by
  intro Q
  rw [filtrationDiagonal_def] at hs ⊢
  let L := fun i ↦ P i (d i)
  have hi := (isPure_iInf_of_surjective_pi_mkQ hs).lTensor_injective S
  let e := iInfEquivOfEq S (baseChange_iInf_of_surjective_pi_mkQ S L hs) hi
  have : Module.Finite R ↥(⨅ i, P i (d i)) := by rw [← intersectionStep_def]; infer_instance
  have : Projective R ↥(⨅ i, P i (d i)) := by rw [← intersectionStep_def]; infer_instance
  rw [intersectionStep_def]
  exact ⟨surjective_pi_mkQ_baseChange S L hs, Module.Finite.equiv e, Projective.of_equiv e⟩

end Submodule
