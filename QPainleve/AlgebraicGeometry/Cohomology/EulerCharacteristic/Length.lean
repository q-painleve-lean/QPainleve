/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Length
public import TauCeti.CategoryTheory.ObjectProperty.AdditiveFunction
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Twist

/-! # Vanishing and additivity of the length Euler characteristic -/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Euler characteristic of an object isomorphic to zero. -/
@[simp] theorem lengthEulerChar_eq_zero_of_isZero (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] {M : X.Modules} (h : IsZero M) : lengthEulerChar R M = 0 := by
  rw [lengthEulerChar_eq_sum_range R M (n := 0) fun i _ ↦ subsingleton_cohomology_of_isZero h i,
    Finset.sum_range_zero]

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))]

theorem isAdditiveOn_lengthEulerChar :
    (isFinitePresentation X).IsAdditiveOn (lengthEulerChar k) := by
  rw [ObjectProperty.isAdditiveOn_iff]
  intro S hs h₁ h₂ _
  have : S.X₁.IsFinitePresentation := h₁
  have : S.X₂.IsFinitePresentation := h₂
  simpa only [twistedEulerChar_one] using twistedEulerChar_eq_add k hs 1

end AlgebraicGeometry.Scheme.Modules
