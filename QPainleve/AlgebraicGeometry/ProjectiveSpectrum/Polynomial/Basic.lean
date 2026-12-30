/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.MvPolynomial.MonomialOrder

/-! # The standard cover of polynomial projective space -/

public section

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The standard charts cover projective space even when the variables and the
coefficient ring belong to different universes. -/
theorem iSup_basicOpen_polynomial_eq_top (R : Type*) (I : Type*) [CommRing R] :
    ⨆ i : I, basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i) = ⊤ :=
  iSup_basicOpen_eq_top _ MvPolynomial.X (MvPolynomial.irrelevant_eq_span_X I R).le

universe u v

variable (R : Type u) [CommRing R] (I : Type v)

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
  exact MvPolynomial.X_pow_ne_zero i n hn

end AlgebraicGeometry.Proj
