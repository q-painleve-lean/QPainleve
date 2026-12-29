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

end Submodule
