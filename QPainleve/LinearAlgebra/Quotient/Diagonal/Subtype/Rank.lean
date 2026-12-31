/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Subtype.Basic

/-! # Diagonal rank on a partial intersection -/

public section

open LinearMap Module Function

namespace Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : ι → Submodule R M) (p : ι → Prop)

local notation "J" => {i // ¬p i}
local notation "H" => (⨅ i : Subtype p, P (Subtype.val i))
local notation "A" => (LinearMap.pi fun i : Subtype p ↦ mkQ (P (Subtype.val i)))
local notation "Q" => (fun i : J ↦ comap (Submodule.subtype H) (P (Subtype.val i)))

/-- A rank test on the full diagonal is equivalent to solving the selected
part and testing rank inside its kernel, provided no remaining principal
parts are lost by the restriction. -/
theorem hasDiagonalRank_iff_subtype (r : ℕ) :
    HasDiagonalRank P r ↔
      Surjective A ∧ (∀ i : J, (H) ⊔ P i.val = ⊤) ∧ HasDiagonalRank Q r := by
  let e := (equivSubtypeMap (H) (⨅ i : J, (Q) i)).trans
    (LinearEquiv.ofEq _ _ (map_subtype_iInf_comap_compl P p))
  rw [hasDiagonalRank_iff, hasDiagonalRank_iff, surjective_pi_mkQ_iff_subtype P p,
    ← Module.Finite.equiv_iff e, ← rankAtStalk_eq_of_equiv e]
  have h : Projective R ↥(⨅ i, P i) ↔ Projective R ↥(⨅ i : J, (Q) i) :=
    ⟨fun _ ↦ Projective.of_equiv e.symm, fun _ ↦ Projective.of_equiv e⟩
  simp only [h, and_assoc]

end Submodule
