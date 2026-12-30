/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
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

universe u v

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

end AlgebraicGeometry.Proj
