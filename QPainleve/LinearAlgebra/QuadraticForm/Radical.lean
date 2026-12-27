/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Radical

/-!
# Radical of a quadratic map with torsion-free target

The kernel of the polar form detects the radical over the integers, where
division by two is unavailable.
-/

public section

namespace QuadraticMap

variable {R M P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup P]
  [Module R M] [Module R P] (Q : QuadraticMap R M P)

/-- The polar form detects the radical whenever doubling is injective on the target. -/
theorem radical_eq_ker_polarBilin_of_isAddTorsionFree [IsAddTorsionFree P] :
    Q.radical = Q.polarBilin.ker := by
  refine le_antisymm Q.radical_le_ker_polarBilin fun x hx ↦ ⟨?_, hx⟩
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) x
  rwa [polarBilin_apply_apply, polar_self, LinearMap.zero_apply, two_nsmul_eq_zero] at h

end QuadraticMap
