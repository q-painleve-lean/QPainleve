/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.Modification.Section
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic

/-!
# Section lattices in polynomial and completed charts

These are the finite-site charts of a local toric connection. The parameter
is `X − ξ` in the affine chart and `X` on the formal disc. Over a general
coefficient ring we show that a flag with finite projective section quotients
ends at a finite projective lattice with the prescribed bounded support.
-/

public section

namespace QPainleve.SectionModification

open Submodule

variable {R : Type*} [CommRing R]

section Polynomial

open Polynomial

variable {M : Type*} [AddCommGroup M] [Module R M] [Module R[X] M]
    [IsScalarTower R R[X] M]

/-- The parameter of a marked section is regular even when the base ring has
nilpotents, and every polynomial restricts to a scalar modulo this parameter. -/
theorem polynomial_parameter (ξ : R) :
    IsLeftRegular (X - C ξ) ∧
      ∀ p : R[X], ∃ r : R, ∃ b : R[X], p = algebraMap R R[X] r + (X - C ξ) * b := by
  refine ⟨(monic_X_sub_C ξ).isRegular.left, fun p ↦ ?_⟩
  have hd : X - C ξ ∣ p - C (p.eval ξ) := by
    rw [dvd_iff_isRoot, IsRoot.def]
    simp
  obtain ⟨b, hb⟩ := hd
  exact ⟨p.eval ξ, b, by rw [algebraMap_eq, ← hb, add_sub_cancel]⟩

/-- A finite sequence of elementary changes along the section `X = ξ` gives a finite
projective modification in the original module. -/
theorem polynomial_flag (ξ : R) (L : ℕ → Submodule R[X] M) (d : ℕ)
    [Module.Finite R[X] (L 0)] [Module.Projective R[X] (L 0)]
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (ht : ∀ i < d, ∀ x ∈ L i, (X - C ξ) • x ∈ L (i + 1))
    (hf : ∀ i < d, Module.Finite R (L i ⧸ (L (i + 1)).comap (L i).subtype))
    (hp : ∀ i < d, Module.Projective R (L i ⧸ (L (i + 1)).comap (L i).subtype)) :
    Module.Finite R[X] (L d) ∧ Module.Projective R[X] (L d) ∧
      IsModificationAlong (Ideal.span {X - C ξ}) (L 0) (L d) := by
  obtain ⟨hr, hs⟩ := polynomial_parameter ξ
  obtain ⟨hF, hP, hmod, _⟩ := finite_projective_of_section_flag L d hr hs hle ht hf hp
  exact ⟨hF, hP, hmod⟩

end Polynomial

section FormalDisc

open PowerSeries

variable {M : Type*} [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [IsScalarTower R R⟦X⟧ M]

/-- On the disc the constant coefficient splits the quotient by the parameter.
This holds over every coefficient ring. -/
theorem powerSeries_parameter (R : Type*) [CommRing R] :
    IsLeftRegular (X : R⟦X⟧) ∧
      ∀ p : R⟦X⟧, ∃ r : R, ∃ b : R⟦X⟧, p = algebraMap R R⟦X⟧ r + X * b := by
  refine ⟨X_mul_injective, fun p ↦ ?_⟩
  have hd : X ∣ p - C (constantCoeff p) := X_dvd_iff.mpr (by simp)
  obtain ⟨b, hb⟩ := hd
  exact ⟨constantCoeff p, b, by rw [algebraMap_eq, ← hb, add_sub_cancel]⟩

/-- Any descending window of formal lattices with finite projective successive
quotients on the section gives a finite projective modification on the completed disc. -/
theorem powerSeries_flag (L : ℕ → Submodule R⟦X⟧ M) (d : ℕ)
    [Module.Finite R⟦X⟧ (L 0)] [Module.Projective R⟦X⟧ (L 0)]
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (ht : ∀ i < d, ∀ x ∈ L i, (X : R⟦X⟧) • x ∈ L (i + 1))
    (hf : ∀ i < d, Module.Finite R (L i ⧸ (L (i + 1)).comap (L i).subtype))
    (hp : ∀ i < d, Module.Projective R (L i ⧸ (L (i + 1)).comap (L i).subtype)) :
    Module.Finite R⟦X⟧ (L d) ∧ Module.Projective R⟦X⟧ (L d) ∧
      IsModificationAlong (Ideal.span {(X : R⟦X⟧)}) (L 0) (L d) := by
  obtain ⟨hr, hs⟩ := powerSeries_parameter R
  obtain ⟨hF, hP, hmod, _⟩ := finite_projective_of_section_flag L d hr hs hle ht hf hp
  exact ⟨hF, hP, hmod⟩

end FormalDisc

end QPainleve.SectionModification
