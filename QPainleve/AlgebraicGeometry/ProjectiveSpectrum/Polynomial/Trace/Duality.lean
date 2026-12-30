/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Orthogonal
public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Consecutive
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Generation
import QPainleve.CategoryTheory.Shift.Subsingleton

/-! # A one-object test for trace duality on the thick subcategory of twists -/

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

open CategoryTheory.Linear ObjectProperty

variable {k : Type*} [CommSemiring k]
    [Linear k (DerivedCategory (Proj (MvPolynomial.homogeneousSubmodule I R)).Modules)]
    {E : Type*} [AddCommMonoid E] [Module k E] (a : ℤ) {d : ℤ}

local notation "P₀" => (O) (a + Fintype.card I)

/-- For a trace going back by the number of coordinates, duality on the source
is equivalent to duality on the thick subcategory of all twists. The remaining
terms of the generating interval are orthogonal on both sides. For instance inference
with a concrete number of coordinates, give the trace source degree as `a + Fintype.card I`. -/
theorem triangEnvelope_twistingSheaf_le_hasTraceDuality_iff
    (τ : ((P₀) ⟶ ((O) a)⟦d⟧) →ₗ[k] E) [(hasTraceDuality τ).IsTriangulated] :
    (ofObj (O)).triangEnvelope ≤ hasTraceDuality τ ↔ hasTraceDuality τ (P₀) := by
  refine triangEnvelope_le_hasTraceDuality_iff_of_consecutive
    (O) a (Fintype.card I) τ ?_ ?_
  · exact prop_singleFunctor_twistingSheaf_of_consecutive R I (hasTraceDuality τ) 0 (a + 1)
  · intro m hm hm'
    exact ⟨subsingleton_hom_twistingSheaf_shift.{u, v, w} R I hm' (by lia),
      fun j ↦ subsingleton_hom_shift_shift_iff.mpr
        (subsingleton_hom_twistingSheaf_shift.{u, v, w} R I hm hm' (d + j))⟩

end AlgebraicGeometry.Proj
