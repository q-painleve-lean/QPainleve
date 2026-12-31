/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import QPainleve.LinearAlgebra.Quotient.Subquotient.Orzech

/-! # Surjectivity down a flag with finite successive quotients -/

public section

namespace Submodule

/-- Surjectivity at the top of a scalar flag implies surjectivity at every stage. -/
theorem IsScalarFlag.map_eq_self_of_map_last {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ}
    {Q P : Submodule R M} {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F) (hP : P.map T = P)
    (j : Fin (n + 1)) : (F j).map T = F j := by
  induction j using Fin.reverseInduction with
  | last => rwa [H.last]
  | cast i ih =>
    have := H.finite i
    exact map_eq_self_of_finite_subquotient (H.monotone (Fin.castSucc_le_succ i))
      (H.invariant_of_last (map_le_iff_le_comap.mp hP.le) _) ih

end Submodule
