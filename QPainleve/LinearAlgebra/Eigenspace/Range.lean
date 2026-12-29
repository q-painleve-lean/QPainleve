/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.LinearAlgebra.Eigenspace.Range
import TauCeti.LinearAlgebra.End.Basic

/-! # Lifting on the complementary primary components -/

public section

namespace Submodule

open Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {T : Module.End R M} {μ a : R} (Q : Submodule R M)

local notation "D" => T - μ • (1 : Module.End R M)
local notation "E" => T.maxGenEigenspace μ

/-- On an invariant submodule, the generalized eigenspace at a scalar
separated from `μ` by a unit lies in the image of the shifted operator.
No finite generation of the submodule is required. -/
theorem inf_genEigenspace_le_map_of_isUnit (n : ℕ∞)
    (hQ : Q ≤ Q.comap T) (hu : IsUnit (a - μ)) :
    Q ⊓ T.genEigenspace a n ≤ Q.map D := by
  have hd : ∀ x ∈ Q, (D) x ∈ Q := le_comap_sub_algebraMap hQ μ
  have he : T.genEigenspace a n = (D).genEigenspace (a - μ) n := by
    ext x
    simp only [mem_genEigenspace, sub_smul, sub_sub_sub_cancel_right]
  rw [he, inf_genEigenspace _ _ hd, map_le_iff_le_comap]
  exact genEigenspace_le_of_range_le (LinearMap.range_restrict (D) hd).le hu n

/-- A stable sum of generalized eigenspaces satisfies the lifting condition at
a centre separated by a unit from the other centres. -/
theorem le_map_sup_of_iSup_inf_genEigenspace {ι : Type*} {r : ι → R} {n : ι → ℕ∞}
    (j : ι) (hu : ∀ i, i ≠ j → IsUnit (r i - r j)) (hQ : Q ≤ Q.comap T)
    (he : (⨆ i, Q ⊓ T.genEigenspace (r i) (n i)) = Q) :
    Q ≤ Q.map (T - r j • (1 : Module.End R M)) ⊔ T.genEigenspace (r j) (n j) := by
  refine he.ge.trans (iSup_le fun i ↦ ?_)
  by_cases hij : i = j
  · subst i
    exact le_sup_of_le_right inf_le_right
  · exact le_sup_of_le_left (Q.inf_genEigenspace_le_map_of_isUnit (n i) hQ (hu i hij))

end Submodule
