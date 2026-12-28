/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.Basic
public import TauCeti.RingTheory.Grassmannian.Basic

/-! # The middle step in a three-term interval -/

public noncomputable section

open Module Module.Grassmannian Function
open scoped Module.Grassmannian

namespace Submodule.Subquotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {U L V : Submodule R M} (hl : L ≤ V) (hu : U ≤ L)

local notation "j" => Subquotient.map (p := L) (q := U) (p' := V) (q' := U)
  LinearMap.id hl le_rfl
local notation "π" => Subquotient.map (p := V) (q := U) (p' := V) (q' := L)
  LinearMap.id le_rfl hu

variable {s : ℕ} [Module.Finite R (V.Subquotient L)] [Projective R (V.Subquotient L)]
    (hr : ∀ x, rankAtStalk (R := R) (V.Subquotient L) x = s)

/-- The intermediate step in the quotient by the lower endpoint. -/
def middle : G(s, V.Subquotient U; R) :=
  ofSurjective π ((map_surjective_iff ..).2 (by simp)) hr

@[simp] theorem toSubmodule_middle :
    (middle (V := V) hu hr).toSubmodule = LinearMap.ker π := by
  rw [middle, toSubmodule_ofSurjective]

include hl in
/-- The submodule of the exhibited point is the lower factor. -/
theorem toSubmodule_middle_eq_range :
    (middle (V := V) hu hr).toSubmodule = LinearMap.range j := by
  rw [toSubmodule_middle, LinearMap.exact_iff.mp (exact_map_id_map_id hl hu)]

include hl in
/-- Pulling the intermediate step back to the ambient module recovers
the original submodule between the two endpoints. -/
@[simp↓] theorem intermediate_middle :
    intermediate V U (middle (V := V) hu hr).toSubmodule = L := by
  ext x
  rw [mem_intermediate_iff, toSubmodule_middle]
  simp only [LinearMap.mem_ker, map_mk, mk_eq_zero_iff, LinearMap.id_apply]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hl hx, hx⟩⟩

end Submodule.Subquotient
