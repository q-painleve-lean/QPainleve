/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# The irrelevant ideal of a polynomial ring

The coefficient ring and coordinate type may live in different universes.
In particular, this covers a finite coordinate type over a large field.
-/

public section

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A variable witnesses that the irrelevant ideal is nonzero over any nontrivial ring. -/
theorem polynomial_irrelevant_ne_bot (R σ : Type*) [CommRing R] [Nontrivial R] [Nonempty σ] :
    HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ R) ≠ ⊥ := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty σ›
  have hm := HomogeneousIdeal.mem_irrelevant_of_mem
    (MvPolynomial.homogeneousSubmodule σ R) one_pos (MvPolynomial.X_mem_homogeneousSubmodule i)
  rw [h, ← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hm
  exact MvPolynomial.X_ne_zero _ hm

end AlgebraicGeometry.Proj
