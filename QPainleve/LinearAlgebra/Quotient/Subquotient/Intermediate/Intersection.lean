/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.Basic
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intersection

/-! # Intermediate submodules under the second isomorphism theorem -/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P Q S : Submodule R M} (h : Q ≤ P) (hs : P ≤ Q ⊔ S)

variable {H K : Submodule R M} (hH : H = P ⊓ S) (hK : K = Q ⊓ S)

local notation "E" => subquotientEquivOfInf h hs hH hK

/-- Restriction of a quotient stage to the given intersection presentation. -/
@[simp] theorem Subquotient.intermediate_comap_subquotientEquivOfInf
    (A : Submodule R (P.Subquotient Q)) :
    intermediate H K (A.comap (E).toLinearMap) = intermediate P Q A ⊓ S := by
  have hp : H ≤ P.comap (LinearMap.id : M →ₗ[R] M) := hH.le.trans inf_le_left
  have hq : K ≤ Q.comap (LinearMap.id : M →ₗ[R] M) := hK.le.trans inf_le_left
  have he : (E).toLinearMap = Subquotient.map LinearMap.id hp hq := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
    rw [LinearEquiv.coe_toLinearMap, subquotientEquivOfInf_mk, map_mk]
    rfl
  rw [he, intermediate_comap_map, comap_id, hH, inf_right_comm,
    inf_eq_right.mpr (intermediate_le A)]

/-- Extension of a stage from the given intersection presentation. -/
@[simp] theorem Subquotient.intermediate_map_subquotientEquivOfInf
    (B : Submodule R (H.Subquotient K)) :
    intermediate P Q (B.map (E).toLinearMap) = Q ⊔ intermediate H K B := by
  let A := B.map (E).toLinearMap
  have hb := intermediate_comap_subquotientEquivOfInf h hs hH hK A
  unfold A at hb
  rw [comap_map_eq_of_injective (E).injective] at hb
  have he := (infIccOrderIsoIccSup S Q).apply_symm_apply
    ⟨intermediate P Q A, le_intermediate h A,
      (intermediate_le A).trans (hs.trans_eq (sup_comm Q S))⟩
  rw [hb, sup_comm, inf_comm (intermediate _ _ _) S]
  exact (congrArg Subtype.val he).symm

-- The canonical comparison is already in simp normal form. It does not match
-- the rules for presentations with explicit endpoint equalities.
@[simp] theorem Subquotient.intermediate_comap_infSubquotientEquivOfLeSup
    (A : Submodule R (P.Subquotient Q)) :
    intermediate (P ⊓ S) (Q ⊓ S) (A.comap (infSubquotientEquivOfLeSup h hs).toLinearMap) =
      intermediate P Q A ⊓ S := by
  simpa only [subquotientEquivOfInf_rfl] using
    intermediate_comap_subquotientEquivOfInf h hs rfl rfl A

-- Match the map before simp rewrites the underlying linear map.
@[simp↓] theorem Subquotient.intermediate_map_infSubquotientEquivOfLeSup
    (B : Submodule R ((P ⊓ S).Subquotient (Q ⊓ S))) :
    intermediate P Q (B.map (infSubquotientEquivOfLeSup h hs).toLinearMap) =
      Q ⊔ intermediate (P ⊓ S) (Q ⊓ S) B := by
  simpa only [subquotientEquivOfInf_rfl] using
    intermediate_map_subquotientEquivOfInf h hs rfl rfl B

end Submodule
