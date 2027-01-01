/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import QPainleve.RingTheory.Pure.Basic

/-! # Scalar extension of grades under lattice shifts -/

public section

open Module

namespace Submodule

variable {N : Type*} [AddCommGroup N] {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (S : Type*) [Ring S] [Algebra R S]

/-- Lattice shifts in a primitive direction transport finite projectivity
of the initial grade to all grades after any scalar extension. -/
theorem finite_projective_grade_baseChange_of_lattice_shifts
    {w : N} {F : ℤ → Submodule R M}
    (ht : ∀ m : Dual ℤ N, ∃ T : M ≃ₗ[R] M, ∀ n, (F n).map T.toLinearMap = F (n + m w))
    (hanti : Antitone F) (hexh : ⨆ j, F j = ⊤) (hw : ∃ d : Dual ℤ N, d w = 1)
    [Module.Finite R ((F 0).Subquotient (F 1))] [Projective R ((F 0).Subquotient (F 1))]
    (n : ℤ) :
    Module.Finite S (((F n).baseChange S).Subquotient ((F (n + 1)).baseChange S)) ∧
      Projective S (((F n).baseChange S).Subquotient ((F (n + 1)).baseChange S)) := by
  have : Module.Flat R (M ⧸ F n) := flat_quotient_of_lattice_shifts hanti hexh ht hw
  have := finite_grade_of_lattice_shifts ht hw n
  have := projective_grade_of_lattice_shifts ht hw n
  let e := baseChangeSubquotientEquiv
    ((isPure_subtype_restrictScalars_of_flat_quotient (R := R) (F n)).lTensor_injective S)
    (Or.inl (hanti (show n ≤ n + 1 by omega)))
  exact ⟨Module.Finite.equiv e, Projective.of_equiv e⟩

end Submodule
