/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.LengthIndex
import TauCeti.RingTheory.Length.Free

/-! # Computing the relative dimension on a finite interval -/

public section

open Module

namespace Submodule

variable {K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    {L P Q U : Submodule K M}

/-- A test subspace is visible in the interval through its trace
`((S ⊓ U) ⊔ L) / L`. Its intersection with the image of an intermediate
step computes the gain from the lower endpoint. -/
theorem lengthIndex_inf_eq_finrank_map_mkQ (S : Submodule K M) (hl : L ≤ P) (hu : P ≤ U) :
    lengthIndex (S ⊓ P) (S ⊓ L) =
      finrank K ↥((S ⊓ U).map L.mkQ ⊓ P.map L.mkQ) := by
  rw [lengthIndex_of_le (inf_le_inf_left S hl), map_inf_eq_map_inf_comap,
    comap_map_eq, ker_mkQ, sup_eq_left.mpr hl, inf_assoc, inf_eq_right.mpr hu,
    ← toNat_length_eq_finrank K ↥((S ⊓ P).map L.mkQ), TauCeti.length_map_mkQ,
    comap_inf, comap_subtype_eq_top.mpr inf_le_left, top_inf_eq]

/-- The signed change for incomparable steps can be read in any
enclosing interval with finite gains from its bottom step. In particular it depends only on the
image of the test subspace there. -/
theorem Commensurable.lengthIndex_inf_eq_sub_finrank
    (ha' : L.Commensurable P) (hb' : L.Commensurable Q)
    (hp : P ∈ Set.Icc L U) (hq : Q ∈ Set.Icc L U) (S : Submodule K M) :
    lengthIndex (S ⊓ Q) (S ⊓ P) =
      (finrank K ↥((S ⊓ U).map L.mkQ ⊓ Q.map L.mkQ) : ℤ) -
      finrank K ↥((S ⊓ U).map L.mkQ ⊓ P.map L.mkQ) := by
  have ha := (Commensurable.refl S).inf ha'
  have hb := (Commensurable.refl S).inf hb'
  rw [← lengthIndex_inf_eq_finrank_map_mkQ S hq.1 hq.2,
    ← lengthIndex_inf_eq_finrank_map_mkQ S hp.1 hp.2, sub_eq_add_neg, neg_lengthIndex]
  exact (hb.symm.lengthIndex_add_lengthIndex ha).symm

end Submodule
