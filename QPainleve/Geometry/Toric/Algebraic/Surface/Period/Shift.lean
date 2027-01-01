/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.PeriodLocalization
public import TauCeti.Geometry.Toric.Algebraic.Surface.Period.Shift

/-!
# Integral shifts of toric centers

Multiplying each center by a power of q changes the signed period by
the negative pairing.

## Main declarations

* `TauCeti.SplitTorus.shiftCenters`: coordinatewise scaling of toric centers by powers of a unit.
* `TauCeti.SplitTorus.periodMap_shiftCenters_of_orthogonal`,
  `TauCeti.SplitTorus.periodMap_shiftCenters_eq_one`,
  `TauCeti.SplitTorus.involutive_shiftCenters_periodMap`, and
  `TauCeti.SplitTorus.period_avoidance_shift_iff`: effect of integral shifts on periods and
  root-avoidance conditions.
* `QPainleve.CharacterTorus.Period.admissible_shiftCenters_iff`: invariance of admissibility
  under shifts orthogonal to the normal class.
-/

public section

open Multiplicative

namespace TauCeti.SplitTorus

variable {ι : Type*} {R : Type*} [CommRing R]

/-- Translation of the centers in a fixed trivialization. -/
def shiftCenters {G : Type*} [Mul G] [Pow G ℤ] (q : G) (h : ι → ℤ) (t : ι → G) : ι → G :=
  (fun i ↦ q ^ h i) * t

/-- As a tuple, the shift is multiplication by the coordinatewise powers of
the parameter. This form rewrites directly under `periodMap`. -/
theorem shiftCenters_def {G : Type*} [Mul G] [Pow G ℤ] (q : G) (h : ι → ℤ) (t : ι → G) :
    shiftCenters q h t = (fun i ↦ q ^ h i) * t := (rfl)

@[simp] theorem shiftCenters_apply {G : Type*} [Mul G] [Pow G ℤ] (q : G) (h : ι → ℤ)
    (t : ι → G) (i : ι) :
    shiftCenters q h t i = q ^ h i * t i := (rfl)

@[simp] theorem shiftCenters_zero {G : Type*} [DivInvMonoid G] (q : G) (t : ι → G) :
    shiftCenters q 0 t = t := by funext i; simp

@[simp] theorem shiftCenters_add {G : Type*} [Group G] (q : G) (h k : ι → ℤ) (t : ι → G) :
    shiftCenters q h (shiftCenters q k t) = shiftCenters q (h + k) t := by
  funext i
  simp [zpow_add, mul_assoc]

section Period

variable [Fintype ι] {N : Type*} [AddCommGroup N] (v : ι → N)
  (d : LinearMap.ker (Fintype.linearCombination ℤ v))
  (q : Rˣ) (t : ι → Rˣ) (h : ι → ℤ)

/-- The normal period is unchanged by a shift orthogonal to the relation. -/
theorem periodMap_shiftCenters_of_orthogonal (hd : h ⬝ᵥ d.val = 0) :
    periodMap v (shiftCenters q h t) (ofAdd d) = periodMap v t (ofAdd d) := by
  rw [shiftCenters_def, periodMap_zpow_mul, hd, neg_zero, zpow_zero, mul_one]

/-- A shift pairing to one with the distinguished relation collapses
the normal period to one. -/
theorem periodMap_shiftCenters_eq_one (ht : periodMap v t (ofAdd d) = q)
    (hd : h ⬝ᵥ d.val = 1) : periodMap v (shiftCenters q h t) (ofAdd d) = 1 := by
  rw [shiftCenters_def, periodMap_zpow_mul, hd, ht, zpow_neg_one, mul_inv_cancel]

/-- Shifting by a period with pairing two inverts that period, so the second shift
recovers all centers. -/
theorem involutive_shiftCenters_periodMap (hd : h ⬝ᵥ d.val = 2) :
    Function.Involutive (fun u : ι → Rˣ ↦ shiftCenters (periodMap v u (ofAdd d)) h u) := by
  intro u
  have he : periodMap v (shiftCenters (periodMap v u (ofAdd d)) h u) (ofAdd d) =
      (periodMap v u (ofAdd d))⁻¹ := by
    rw [shiftCenters_def, periodMap_zpow_mul, hd, zpow_neg, zpow_two, mul_inv_rev,
      mul_inv_cancel_left]
  dsimp only
  rw [he]
  funext i
  simp

/-- For each relation the shift merely permutes the excluded powers of q.
The formulation with units also detects collisions in residue fields. -/
@[simp↓]
theorem period_avoidance_shift_iff (x : LinearMap.ker (Fintype.linearCombination ℤ v)) :
    (∀ n : ℤ, IsUnit ((periodMap v (shiftCenters q h t) (ofAdd x) : R) - ↑(q ^ n))) ↔
      ∀ n : ℤ, IsUnit ((periodMap v t (ofAdd x) : R) - ↑(q ^ n)) := by
  let k := h ⬝ᵥ x.val
  have he (n : ℤ) :
      ((periodMap v (shiftCenters q h t) (ofAdd x) : R) - ↑(q ^ n)) * ↑(q ^ k) =
        (periodMap v t (ofAdd x) : R) - ↑(q ^ (n + k)) := by
    rw [shiftCenters_def, periodMap_zpow_mul, sub_mul, Units.val_mul, zpow_neg,
      Units.inv_mul_cancel_right, zpow_add, Units.val_mul]
  refine (Equiv.addRight k).forall_congr fun n ↦ ?_
  rw [Equiv.coe_addRight, ← he, (q ^ k).isUnit.mul_right_iff]

/-- For q of infinite order the orthogonality condition is necessary as
well as sufficient for a shift to preserve the normal period. -/
theorem periodMap_shiftCenters_eq_iff (hq : Function.Injective fun n : ℤ ↦ q ^ n) :
    periodMap v (shiftCenters q h t) (ofAdd d) = periodMap v t (ofAdd d) ↔
      h ⬝ᵥ d.val = 0 := by
  rw [shiftCenters_def, periodMap_zpow_mul, mul_eq_left]
  simpa using (hq.eq_iff (a := -(h ⬝ᵥ d.val)) (b := 0))

end Period

/-- Scalar extension of centers commutes with the shift. -/
theorem map_shiftCenters {G G' F : Type*} [Group G] [DivisionMonoid G']
    [FunLike F G G'] [MonoidHomClass F G G'] (f : F) (q : G) (t : ι → G) (h : ι → ℤ) :
    f ∘ shiftCenters q h t = shiftCenters (f q) h (f ∘ t) := by
  funext i
  simp only [Function.comp_apply, shiftCenters_apply, map_mul, map_zpow]

end TauCeti.SplitTorus

namespace QPainleve.CharacterTorus.Period

open TauCeti.SplitTorus

variable {N I R : Type*} [AddCommGroup N] [Fintype I] [CommRing R] {v : I → N}
    {d : (Fintype.linearCombination ℤ v).ker} {roots : Set (Fintype.linearCombination ℤ v).ker}
    {h : I → ℤ}

/-- An integral shift orthogonal to the normal class preserves the exclusions over every ring. -/
theorem admissible_shiftCenters_iff (hd : h ⬝ᵥ d.val = 0) (t : I → Rˣ) :
    Admissible d roots (periodMap v (shiftCenters (periodMap v t (ofAdd d)) h t)) ↔
      Admissible d roots (periodMap v t) := by
  rw [admissible_iff_isUnit_sub, admissible_iff_isUnit_sub,
    periodMap_shiftCenters_of_orthogonal _ _ _ _ _ hd]
  exact and_congr_right fun _ ↦ forall_congr' fun x ↦ forall_congr' fun _ ↦
    period_avoidance_shift_iff _ _ _ _ _

end QPainleve.CharacterTorus.Period
