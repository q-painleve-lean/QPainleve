/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Surface.Period.Map
public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Label.Difference

/-!
# Signed periods on pairs of labels

Evaluate the signed inverse convention of Tau Ceti's period map on sums
and differences of two coordinate vectors.
-/

public section

namespace TauCeti.SplitTorus

open TauCeti Multiplicative

variable {ι N : Type*} [Fintype ι] [AddCommGroup N] (v : ι → N)

local notation "V" => Fintype.linearCombination ℤ v

variable {R : Type*} [CommRing R] (t : ι → Rˣ)

/-- The signed period character commutes with every coefficient change. -/
theorem map_periodMap {S : Type*} [CommRing S] (f : R →+* S) (x : Multiplicative (V).ker) :
    Units.map (f : R →* S) (periodMap v t x) =
      periodMap v (fun j ↦ Units.map (f : R →* S) (t j)) x := by
  simp only [periodMap_apply, map_torusCharacter, Units.map_neg, map_inv]

variable [DecidableEq ι]

/-- The signed period for a difference on coincident rays. -/
@[simp high]
theorem periodMap_sub_single {i j : ι}
    (h : Pi.single i 1 - Pi.single j 1 ∈ (V).ker) :
    periodMap v t (ofAdd ⟨Pi.single i 1 - Pi.single j 1, h⟩) = t j / t i := by
  rw [periodMap_apply, toAdd_ofAdd, torusCharacter_sub, torusCharacter_single,
    torusCharacter_single, zpow_one, zpow_one, neg_div_neg_eq, inv_div_inv]

/-- The signed period for a sum on opposite rays. -/
@[simp high]
theorem periodMap_add_single {i j : ι}
    (h : Pi.single i 1 + Pi.single j 1 ∈ (V).ker) :
    periodMap v t (ofAdd ⟨Pi.single i 1 + Pi.single j 1, h⟩) = (t i * t j)⁻¹ := by
  rw [periodMap_apply, toAdd_ofAdd, torusCharacter_add, torusCharacter_single,
    torusCharacter_single, zpow_one, zpow_one, neg_mul_neg, mul_inv]

end TauCeti.SplitTorus

namespace QPainleve.Toric

open TauCeti.SplitTorus Multiplicative

variable {N I : Type*} [AddCommGroup N] [Fintype I] (v : I → N) {i j : I}
    (h : v i = v j) {R : Type*} [CommRing R] (z : I → Rˣ)

/-- The signed period of a same-ray label difference is the ratio of the two centers. -/
@[simp high] theorem periodMap_labelDifference :
    periodMap v z (ofAdd (labelDifference v h)) = z j / z i := by
  classical
  have hk := (labelDifference v h).property
  rw [labelDifference_val] at hk
  rw [show labelDifference v h = ⟨_, hk⟩ from Subtype.ext (labelDifference_val v h)]
  exact periodMap_sub_single v z hk

end QPainleve.Toric
