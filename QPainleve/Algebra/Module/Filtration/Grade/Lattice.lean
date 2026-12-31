/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! # Grades of filtrations shifted by lattice characters -/

public section

namespace Submodule

open Module

/-- In a primitive direction all grades are isomorphic to the initial one. -/
theorem nonempty_gradeEquiv_of_lattice_shifts {N R M : Type*} [AddCommGroup N] [Ring R]
    [AddCommGroup M] [Module R M] {v : N} {F : ℤ → Submodule R M}
    (ht : ∀ m : Dual ℤ N, ∃ T : M ≃ₗ[R] M, ∀ n, (F n).map T.toLinearMap = F (n + m v))
    (h : ∃ d : Dual ℤ N, d v = 1) (n : ℤ) :
    Nonempty ((F 0).Subquotient (F 1) ≃ₗ[R] (F n).Subquotient (F (n + 1))) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨T, hT⟩ := ht (n • d)
  refine ⟨Subquotient.congr T ?_ ?_⟩
  · simpa [hd] using hT 0
  · simpa [hd, add_comm] using hT 1

variable {N : Type*} [AddCommGroup N] {v : N}

section

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {F : ℤ → Submodule R M}
    (ht : ∀ m : Dual ℤ N, ∃ T : M ≃ₗ[R] M, ∀ n, (F n).map T.toLinearMap = F (n + m v))
    (h : ∃ d : Dual ℤ N, d v = 1)

include ht h

/-- Finiteness of the initial grade propagates in a primitive direction. -/
theorem finite_grade_of_lattice_shifts [Module.Finite R ((F 0).Subquotient (F 1))] (n : ℤ) :
    Module.Finite R ((F n).Subquotient (F (n + 1))) := by
  obtain ⟨e⟩ := nonempty_gradeEquiv_of_lattice_shifts ht h n
  exact Module.Finite.equiv e

/-- Projectivity of the initial grade propagates in a primitive direction. -/
theorem projective_grade_of_lattice_shifts [Projective R ((F 0).Subquotient (F 1))] (n : ℤ) :
    Projective R ((F n).Subquotient (F (n + 1))) := by
  obtain ⟨e⟩ := nonempty_gradeEquiv_of_lattice_shifts ht h n
  exact Projective.of_equiv e

end

/-- Primitive shifts preserve the entire local rank function of the initial grade. -/
theorem rankAtStalk_grade_of_lattice_shifts {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {F : ℤ → Submodule R M}
    (ht : ∀ m : Dual ℤ N, ∃ T : M ≃ₗ[R] M, ∀ n, (F n).map T.toLinearMap = F (n + m v))
    (h : ∃ d : Dual ℤ N, d v = 1) (n : ℤ) :
    rankAtStalk (R := R) ((F n).Subquotient (F (n + 1))) =
      rankAtStalk (R := R) ((F 0).Subquotient (F 1)) := by
  obtain ⟨e⟩ := nonempty_gradeEquiv_of_lattice_shifts ht h n
  exact (rankAtStalk_eq_of_equiv e).symm

end Submodule
