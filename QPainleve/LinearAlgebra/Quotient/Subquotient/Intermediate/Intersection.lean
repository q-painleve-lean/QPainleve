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

local notation "e" => infSubquotientEquivOfLeSup h hs

/-- On taking representatives, the preimage of a quotient stage under the
second isomorphism theorem amounts to intersection with the restricting submodule. -/
theorem Subquotient.intermediate_comap_infSubquotientEquivOfLeSup
    (A : Submodule R (P.Subquotient Q)) :
    intermediate (P ⊓ S) (Q ⊓ S) (A.comap (e).toLinearMap) = intermediate P Q A ⊓ S := by
  ext x
  rw [mem_inf, mem_intermediate_iff, mem_intermediate_iff]
  constructor
  · rintro ⟨hx, ha⟩
    rw [mem_comap, LinearEquiv.coe_toLinearMap, infSubquotientEquivOfLeSup_apply_mk] at ha
    exact ⟨⟨hx.1, ha⟩, hx.2⟩
  · rintro ⟨⟨hx, ha⟩, hx'⟩
    refine ⟨⟨hx, hx'⟩, ?_⟩
    rw [mem_comap, LinearEquiv.coe_toLinearMap, infSubquotientEquivOfLeSup_apply_mk]
    exact ha

include h hs in
/-- Recover any intermediate stage by adding the denominator to its
intersection with a submodule surjecting onto the total quotient. -/
theorem Subquotient.sup_inf_intermediate_eq (A : Submodule R (P.Subquotient Q)) :
    Q ⊔ (S ⊓ intermediate P Q A) = intermediate P Q A := by
  have ha : Q ≤ intermediate P Q A := by
    have := intermediate_le_intermediate_iff.mpr (bot_le : ⊥ ≤ A)
    rwa [intermediate_bot, inf_eq_right.mpr h] at this
  have hb : intermediate P Q A ≤ P := by
    simpa only [intermediate_top] using intermediate_le_intermediate_iff.mpr (le_top : A ≤ ⊤)
  rw [← sup_inf_assoc_of_le _ ha, inf_eq_right.mpr (hb.trans hs)]

/-- On representatives, mapping a stage forward adds the original denominator. -/
theorem Subquotient.intermediate_map_infSubquotientEquivOfLeSup
    (B : Submodule R ((P ⊓ S).Subquotient (Q ⊓ S))) :
    intermediate P Q (B.map (e).toLinearMap) = Q ⊔ intermediate (P ⊓ S) (Q ⊓ S) B := by
  have hb := intermediate_comap_infSubquotientEquivOfLeSup h hs (B.map (e).toLinearMap)
  rw [comap_map_eq_of_injective (e).injective] at hb
  rw [hb, inf_comm (intermediate _ _ _) S, sup_inf_intermediate_eq h hs]

variable {H K : Submodule R M} (hH : H = P ⊓ S) (hK : K = Q ⊓ S)

local notation "E" => subquotientEquivOfInf h hs hH hK

/-- Restriction of a quotient stage to the given intersection presentation. -/
theorem Subquotient.intermediate_comap_subquotientEquivOfInf (A : Submodule R (P.Subquotient Q)) :
    intermediate H K (A.comap (E).toLinearMap) = intermediate P Q A ⊓ S := by
  subst H K
  rw [subquotientEquivOfInf_rfl, intermediate_comap_infSubquotientEquivOfLeSup]

/-- Extension of a stage from the given intersection presentation. -/
theorem Subquotient.intermediate_map_subquotientEquivOfInf (B : Submodule R (H.Subquotient K)) :
    intermediate P Q (B.map (E).toLinearMap) = Q ⊔ intermediate H K B := by
  subst H K
  rw [subquotientEquivOfInf_rfl, intermediate_map_infSubquotientEquivOfLeSup]

end Submodule
