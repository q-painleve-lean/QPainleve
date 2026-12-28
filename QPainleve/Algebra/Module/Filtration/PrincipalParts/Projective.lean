/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Splitting

/-!
# Principal parts of exhaustive decreasing filtrations

For a fixed level only the earlier grades enter the principal parts.
The splitting is noncanonical, and neither separatedness nor a bound
on the ranks of the grades is required.
-/

public section

open Module DirectSum

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {F : ℤ → Submodule R M} (ha : Antitone F)

variable (hex : ⨆ j, F j = ⊤) {c : ℤ}
    (hp : ∀ j < c, Projective R ((F j).Subquotient (F (j + 1))))

include hp in
private theorem projective_lower (n : ℕ) :
    Projective R ((F (c - ↑(n + 1))).Subquotient (F (c - n))) := by
  have H := hp (c - ↑(n + 1)) (by omega)
  rw [show c - ↑(n + 1) + 1 = c - n by omega] at H
  exact H

include ha hex hp

/-- Principal parts at level c are noncanonically the direct sum of all
the grades strictly below c, ordered from the nearest to the farthest. -/
theorem nonempty_quotient_equiv_grades :
    Nonempty ((M ⧸ F c) ≃ₗ[R] ⨁ n : ℕ, (F (c - ↑(n + 1))).Subquotient (F (c - n))) := by
  let P (n : ℕ) := F (c - n)
  have hm : Monotone P := fun i j h ↦ ha (by omega)
  have he : ⨆ n, P n = ⊤ :=
    (ha.dual_left.iSup_comp_eq (s := fun n : ℕ ↦ OrderDual.toDual (c - n))
      (fun j ↦ ⟨(c - OrderDual.ofDual j).toNat, by
        change c - ↑(c - OrderDual.ofDual j).toNat ≤ OrderDual.ofDual j
        omega⟩)).trans hex
  have H := nonempty_quotient_equiv_directSum hm he (projective_lower hp)
  rwa [show P 0 = F c by simp [P]] at H

/-- The entire principal-parts module is projective. -/
theorem projective_quotient_of_projective_grades : Projective R (M ⧸ F c) := by
  have := projective_lower hp
  obtain ⟨e⟩ := nonempty_quotient_equiv_grades ha hex hp
  exact Projective.of_equiv e.symm

end Submodule
