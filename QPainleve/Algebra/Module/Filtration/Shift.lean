/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
import QPainleve.Order.CompleteLattice
import Mathlib.Algebra.Order.Group.Int

/-!
# Intersections under a shift of filtrations
-/

public section

namespace Submodule

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {P : ι → ℤ → Submodule R M} {F : M ≃ₗ[R] M} {a : ι → ℤ}
  (hf : ∀ i k, (P i k).map F.toLinearMap = P i (k + a i))

include hf

/-- An equivalence shifts intersections by the componentwise degrees. -/
theorem map_iInf_shift (l : ι → ℤ) :
    (⨅ i, P i (l i)).map F.toLinearMap = ⨅ i, P i ((l + a) i) := by
  simp_rw [Pi.add_apply, ← hf]
  exact (Submodule.orderIsoMapComap F).map_iInf _

/-- The smaller lattice imposes the stronger bound at every label. -/
theorem inf_map_iInf_shift (ha : ∀ i, Antitone (P i)) (l : ι → ℤ) :
    (⨅ i, P i (l i)) ⊓ (⨅ i, P i (l i)).map F.toLinearMap =
      ⨅ i, P i (l i + max 0 (a i)) := by
  rw [map_iInf_shift hf, iInf_inf_iInf_eq_iInf_max_of_antitone ha l (l + a)]
  simp [add_max]

end Submodule
