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

variable {ι N R M : Type*} [AddCommGroup N] [Ring R]
    [AddCommGroup M] [Module R M] {v : ι → N} {F : ι → ℤ → Submodule R M}
    (ht : ∀ m : Dual ℤ N, ∃ T : M ≃ₗ[R] M, ∀ i n, (F i n).map T.toLinearMap = F i (n + m (v i)))

include ht in
/-- In a primitive direction all grades are isomorphic to the initial one. -/
theorem nonempty_gradeEquiv_of_lattice_shifts (i : ι) (h : ∃ d : Dual ℤ N, d (v i) = 1)
    (n : ℤ) :
    Nonempty ((F i 0).Subquotient (F i 1) ≃ₗ[R] (F i n).Subquotient (F i (n + 1))) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨T, hT⟩ := ht (n • d)
  exact ⟨Subquotient.congr T (by simpa [hd] using hT i 0)
    (by simpa [hd, add_comm] using hT i 1)⟩

end Submodule
