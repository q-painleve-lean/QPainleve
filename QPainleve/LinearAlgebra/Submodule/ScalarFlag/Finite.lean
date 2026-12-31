/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic

/-! # Finite projective intervals in scalar flags -/

public section

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every interval in a scalar flag is finite projective, including
the zero quotient when the steps are taken in reverse order. -/
theorem IsScalarFlag.finite_projective_subquotient {r : ℕ} {c : Fin r → R} {d : Fin r → ℕ}
    {P Q : Submodule R M} {F : Fin (r + 1) → Submodule R M} {f : Module.End R M}
    (h : IsScalarFlag f c d Q P F) (i j : Fin (r + 1)) :
    Module.Finite R ((F i).Subquotient (F j)) ∧
      Module.Projective R ((F i).Subquotient (F j)) := by
  induction i using Fin.induction with
  | zero =>
    have := Subquotient.subsingleton_iff.mpr (h.monotone (Fin.zero_le j))
    exact ⟨inferInstance, inferInstance⟩
  | succ i ih =>
    by_cases hj : i.succ ≤ j
    · have := Subquotient.subsingleton_iff.mpr (h.monotone hj)
      exact ⟨inferInstance, inferInstance⟩
    have hl := h.monotone (Fin.castSucc_le_succ i)
    have hu := h.monotone (Fin.le_castSucc_iff.mpr (not_le.mp hj))
    have := h.finite i
    have := h.projective i
    obtain ⟨_, _⟩ := ih
    exact ⟨finite_subquotient_trans hl hu, projective_subquotient_trans hl hu⟩

end Submodule
