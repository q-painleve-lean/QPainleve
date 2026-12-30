/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Generation
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Acyclic
public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Interval
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Integral

/-! # Sharpness of the length of the collection of consecutive twists -/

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

/-- Backward maps in a block of consecutive twists vanish in every degree. -/
theorem subsingleton_hom_twistingSheaf_shift {a b : ℤ} (hab : a < b)
    (hb : b < a + Fintype.card I) (j : ℤ) :
    Subsingleton ((O) b ⟶ ((O) a)⟦j⟧) := by
  have := isInvertible_polynomialTwistingSheaf R I
  exact subsingleton_hom_shift_of_tensor_add (twistingSheaf 𝒜)
    (polynomialTwistingSheafTensorIso R I)
    (subsingleton_cohomology_polynomial_twistingSheaf R I (by lia) (by lia)) j

/-- Over any nonzero base ring, a consecutive interval generates the thick
subcategory of all twists exactly when its length is at least the number of
homogeneous coordinates. -/
theorem triangEnvelope_consecutive_twistingSheaf_eq_iff [Nonempty I] [Nontrivial R]
    (a b : ℤ) :
    (ObjectProperty.ofObj (fun i : Set.Ico a b ↦ (O) i.val)).triangEnvelope =
      (ObjectProperty.ofObj (O)).triangEnvelope ↔ a + Fintype.card I ≤ b := by
  have := nonempty_polynomial R I
  have := isInvertible_polynomialTwistingSheaf R I
  let s : I → (𝟙_ (X).Modules ⟶ twistingSheaf 𝒜 1) := polynomialCoordinate R I
  have hs : ∀ x : X, ∃ i, IsIso ((linearStalkFunctor x).map (s i)) :=
    exists_isIso_linearStalkFunctor_map_polynomialCoordinate R I
  exact Scheme.Modules.triangEnvelope_singleFunctor_Ico_eq_iff (twistingSheaf 𝒜)
    (polynomialTwistingSheafTensorIso R I) s hs
    (fun _ ↦ subsingleton_cohomology_polynomial_twistingSheaf R I) a b

end AlgebraicGeometry.Proj
