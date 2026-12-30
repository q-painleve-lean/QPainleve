/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinates
public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Interval

/-! # Consecutive twists on polynomial projective space -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open CategoryTheory.MonoidalCategory DerivedCategory TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Proj

open Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type (max u v)) (I : Type v) [CommRing R] [Fintype I]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "X" => Proj 𝒜

variable [HasDerivedCategory.{w} (Proj (MvPolynomial.homogeneousSubmodule I R)).Modules]

local notation "O" => fun m : ℤ ↦
  (Functor.obj (singleFunctor (Scheme.Modules X) (0 : ℤ)) (twistingSheaf 𝒜 m))

/-- On projective space, any family of consecutive twists as long as the
number of homogeneous coordinates generates every twist. -/
theorem prop_singleFunctor_twistingSheaf_of_consecutive
    (P : ObjectProperty (DerivedCategory (Proj 𝒜).Modules))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (a : ℤ) (h : ∀ m : ℤ, a ≤ m → m < a + Fintype.card I → P ((O) m)) (b : ℤ) :
    P ((O) b) := by
  have := isInvertible_polynomialTwistingSheaf R I
  obtain ⟨s, hs⟩ := exists_generatingSections_polynomialTwistingSheaf_one R I
  exact prop_singleFunctor_of_tensor_add (twistingSheaf 𝒜)
    (polynomialTwistingSheafTensorIso R I) s hs P a h b

end AlgebraicGeometry.Proj
