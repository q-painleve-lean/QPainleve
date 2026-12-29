/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.LinearAlgebra.Dual.Defs

/-! # Grades of filtrations shifted by lattice characters -/

public section

namespace Submodule

open Module

/-- Transport a grade using only the two adjacent steps, without a global shift. -/
theorem nonempty_gradeEquiv_of_map {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {F : ℤ → Submodule R M} {a b : ℤ} (T : M ≃ₗ[R] M)
    (h₀ : (F a).map T.toLinearMap = F b)
    (h₁ : (F (a + 1)).map T.toLinearMap = F (b + 1)) :
    Nonempty ((F a).Subquotient (F (a + 1)) ≃ₗ[R] (F b).Subquotient (F (b + 1))) :=
  ⟨Subquotient.congr T h₀ h₁⟩

/-- In a primitive direction all grades are isomorphic to the initial one. -/
theorem nonempty_gradeEquiv_of_lattice_shifts {N R M : Type*} [AddCommGroup N] [Ring R]
    [AddCommGroup M] [Module R M] {v : N} {F : ℤ → Submodule R M}
    (ht : ∀ m : Dual ℤ N, ∃ T : M ≃ₗ[R] M, ∀ n, (F n).map T.toLinearMap = F (n + m v))
    (h : ∃ d : Dual ℤ N, d v = 1) (n : ℤ) :
    Nonempty ((F 0).Subquotient (F 1) ≃ₗ[R] (F n).Subquotient (F (n + 1))) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨T, hT⟩ := ht (n • d)
  exact nonempty_gradeEquiv_of_map (F := F) (a := 0) (b := n) T
    (by simpa [hd] using hT 0) (by simpa [hd, add_comm] using hT 1)

end Submodule
