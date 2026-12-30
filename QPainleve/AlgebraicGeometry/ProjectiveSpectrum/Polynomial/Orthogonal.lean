/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Acyclic
public import QPainleve.AlgebraicGeometry.Modules.Ext.TensorOrthogonal
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinates

/-! # Backward orthogonality of consecutive twists -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open CategoryTheory.MonoidalCategory DerivedCategory TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Proj

open Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) (I : Type v) [CommRing R] [Fintype I]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "X" => Proj 𝒜

variable [HasDerivedCategory.{w} (Proj (MvPolynomial.homogeneousSubmodule I R)).Modules]

local notation "O" => fun m : ℤ ↦
  (Functor.obj (singleFunctor (Scheme.Modules X) (0 : ℤ)) (twistingSheaf 𝒜 m))

/-- Backward maps in a block of consecutive twists vanish in every degree. -/
theorem subsingleton_hom_twistingSheaf_shift {a b : ℤ} (hab : a < b)
    (hb : b < a + Fintype.card I) (j : ℤ) :
    Subsingleton ((O) b ⟶ ((O) a)⟦j⟧) := by
  exact subsingleton_hom_shift_of_tensor_add (twistingSheaf 𝒜)
    (polynomialTwistingSheafTensorIso R I b (a - b) ≪≫
      eqToIso (congrArg (twistingSheaf 𝒜) (add_sub_cancel _ _)))
    (subsingleton_cohomology_polynomial_twistingSheaf R I (by lia) (by lia)) j

end AlgebraicGeometry.Proj
