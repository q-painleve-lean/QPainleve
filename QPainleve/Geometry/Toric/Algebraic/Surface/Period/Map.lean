/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Label.Difference
public import TauCeti.Algebra.Group.FreeAbelianCharacter
public import TauCeti.Geometry.Toric.Algebraic.Surface.Period.Map

/-!
# Signed periods: coefficient changes and pairwise label evaluations

This module extends Tau Ceti's `TauCeti.SplitTorus.periodMap` with compatibility under arbitrary
coefficient ring homomorphisms and explicit evaluations on same-ray differences and opposite-ray
sums of labels.

## Main declarations

* `TauCeti.SplitTorus.periodMap_eq_iff` and `TauCeti.SplitTorus.periodMap_map`:
  equality criterion and base-change functoriality of the signed period map.
* `TauCeti.SplitTorus.periodMap_sub_single`, `TauCeti.SplitTorus.periodMap_add_single`, and
  `QPainleve.Toric.periodMap_labelDifference`: explicit evaluations on same-ray differences and
  opposite-ray sums.
-/

public noncomputable section

open Multiplicative TauCeti

universe u v

namespace TauCeti.SplitTorus

variable {N : Type v} [AddCommGroup N] {ι : Type*} [Fintype ι] (v : ι → N)
  {R : Type u} [CommRing R]

local notation "V" => Fintype.linearCombination ℤ v

variable (s t : ι → Rˣ)

/-- Equality of signed periods tests equality of center characters on the charge kernel. -/
theorem periodMap_eq_iff :
    periodMap v s = periodMap v t ↔
      ∀ a ∈ (V).toAddMonoidHom.ker,
        freeAbelianPiCharEquiv.symm s (ofAdd a) = freeAbelianPiCharEquiv.symm t (ofAdd a) := by
  rw [periodMap_eq_signChar_mul_inv, periodMap_eq_signChar_mul_inv, mul_right_inj]
  refine Iff.trans (b := relationCharHom v s = relationCharHom v t)
    (inv_inj (a := relationCharHom v s)) ?_
  rw [MonoidHom.ext_iff, Multiplicative.forall, Subtype.forall]
  simp [torusCharacter_def]

/-- Period evaluation is compatible with every change of coefficients. -/
@[simp] theorem periodMap_map {S : Type*} [CommRing S] (f : R →+* S) :
    periodMap v (fun i ↦ Units.map f (t i)) =
      (Units.map (f : R →* S)).comp (periodMap v t) := by
  apply MonoidHom.ext
  intro a
  rw [MonoidHom.comp_apply, periodMap_apply, periodMap_apply, map_torusCharacter]
  simp only [Units.map_neg, map_inv]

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
  have hdef : labelDifference v h = ⟨_, hk⟩ := Subtype.ext (labelDifference_val v h)
  rw [hdef]
  exact periodMap_sub_single v z hk

end QPainleve.Toric
