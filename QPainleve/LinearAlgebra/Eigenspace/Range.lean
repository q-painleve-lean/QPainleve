/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.LinearAlgebra.Eigenspace.Range

/-! # Lifting on the complementary primary components -/

public section

namespace Submodule

open Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {T : Module.End R M} {μ a : R} {Q P : Submodule R M}

local notation "D" => T - μ • (1 : Module.End R M)
local notation "E" => T.maxGenEigenspace μ

/-- On an invariant submodule, the primary component at a scalar
separated from `μ` by a unit lies in the image of the shifted operator.
No finite generation of the submodule is required. -/
theorem inf_maxGenEigenspace_le_map_of_isUnit (hQ : Q ≤ Q.comap T) (hu : IsUnit (a - μ)) :
    Q ⊓ T.maxGenEigenspace a ≤ Q.map D := by
  have hd : ∀ x ∈ Q, (D) x ∈ Q := fun x hx ↦ Q.sub_mem (hQ hx) (Q.smul_mem μ hx)
  have he : T.maxGenEigenspace a = (D).maxGenEigenspace (a - μ) := by
    ext x
    simp only [mem_maxGenEigenspace, sub_smul, sub_sub_sub_cancel_right]
  rw [he]
  rintro x ⟨hx, hx'⟩
  have ht : (⟨x, hx⟩ : Q) ∈ genEigenspace (LinearMap.restrict (D) hd) (a - μ) ⊤ := by
    rw [genEigenspace_restrict]
    exact hx'
  obtain ⟨y, hy⟩ := genEigenspace_le_of_range_le le_rfl hu ⊤ ht
  exact ⟨y, y.property, congrArg Subtype.val hy⟩

/-- A stable sum of primary parts satisfies the lifting condition at
a centre separated by a unit from the other centres. -/
theorem le_map_sup_of_iSup_inf_maxGenEigenspace {ι : Type*} {r : ι → R}
    (j : ι) (hu : ∀ i, i ≠ j → IsUnit (r i - r j)) (hQ : Q ≤ Q.comap T)
    (he : (⨆ i, Q ⊓ T.maxGenEigenspace (r i)) = Q) :
    Q ≤ Q.map (T - r j • (1 : Module.End R M)) ⊔ T.maxGenEigenspace (r j) := by
  refine he.ge.trans (iSup_le fun i ↦ ?_)
  by_cases hij : i = j
  · subst i
    exact le_sup_of_le_right inf_le_right
  · exact le_sup_of_le_left (inf_maxGenEigenspace_le_map_of_isUnit hQ (hu i hij))

end Submodule
