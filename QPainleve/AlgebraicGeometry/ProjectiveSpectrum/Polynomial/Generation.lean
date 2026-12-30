/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Consecutive

/-! # Consecutive twists on polynomial projective space -/

public noncomputable section

open CategoryTheory DerivedCategory

universe u v w

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) (I : Type v) [CommRing R] [Fintype I]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R

variable [HasDerivedCategory.{w} (Proj (MvPolynomial.homogeneousSubmodule I R)).Modules]

/-- On projective space, any family of consecutive twists as long as the
number of homogeneous coordinates generates every twist in the same cohomological degree. -/
theorem prop_singleFunctor_twistingSheaf_of_consecutive
    (P : ObjectProperty (DerivedCategory (Proj 𝒜).Modules))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (j a : ℤ) (h : ∀ m : ℤ, a ≤ m → m < a + Fintype.card I →
      P ((singleFunctor _ j).obj (twistingSheaf 𝒜 m))) (b : ℤ) :
    P ((singleFunctor _ j).obj (twistingSheaf 𝒜 b)) :=
  prop_singleFunctor_twistingSheaf_of_degreeOne_cover MvPolynomial.X
    (MvPolynomial.X_mem_homogeneousSubmodule (R := R))
    (iSup_basicOpen_eq_top _ MvPolynomial.X (MvPolynomial.irrelevant_eq_span_X I R).le)
    P j a h b

end AlgebraicGeometry.Proj
