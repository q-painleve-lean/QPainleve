/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Cohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology

/-! # Acyclic twists on polynomial projective space -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Proj

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type (max u v)) [CommRing R] (I : Type v)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R

/-- Polynomial projective space over a nonzero ring is nonempty if there is a coordinate. -/
theorem nonempty_polynomial [Nontrivial R] [Nonempty I] : Nonempty (Proj 𝒜) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  by_contra! h
  have he : basicOpen 𝒜 (MvPolynomial.X i) = ⊥ := by
    ext x
    exact isEmptyElim x
  obtain ⟨n, hn⟩ := (basicOpen_eq_bot_iff_isNilpotent
    (MvPolynomial.X_mem_homogeneousSubmodule (R := R) i) one_pos).mp he
  have := congrArg (MvPolynomial.eval (fun _ : I ↦ (1 : R))) hn
  simp at this

/-- On projective space of dimension `card I - 1`, every twist strictly between the
canonical degree and zero has vanishing cohomology in every degree. -/
theorem subsingleton_cohomology_polynomial_twistingSheaf [Fintype I] {m : ℤ}
    (hm : -(Fintype.card I : ℤ) < m) (hm' : m < 0) (q : ℕ) :
    Subsingleton (Cohomology (twistingSheaf 𝒜 m) q) := by
  classical
  let : (Proj 𝒜).Over (Spec (.of R)) := ⟨toSpecCoeff 𝒜⟩
  let b := Pi.basisFun R I
  refine (b.cohomologyPolynomialTwistingSheafLinearEquiv rfl m q).toEquiv.subsingleton_congr.mpr ?_
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hm' b
  · exact b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt hm hq

end AlgebraicGeometry.Proj
