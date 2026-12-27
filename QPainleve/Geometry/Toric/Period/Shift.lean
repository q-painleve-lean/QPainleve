/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Surface.Period.Shift

/-!
# Integral shifts of toric centers

Multiplying each center by a power of q changes the signed period by
the negative pairing.
-/

public section

open Multiplicative

namespace TauCeti.SplitTorus

variable {ι : Type*} {R : Type*} [CommRing R]

/-- Translation of the centers in a fixed trivialization. -/
def shiftCenters {G : Type*} [Group G] (q : G) (h : ι → ℤ) (t : ι → G) : ι → G :=
  (fun i ↦ q ^ h i) * t

/-- As a tuple, the shift is multiplication by the coordinatewise powers of
the parameter. This form rewrites directly under `periodMap`. -/
theorem shiftCenters_def {G : Type*} [Group G] (q : G) (h : ι → ℤ) (t : ι → G) :
    shiftCenters q h t = (fun i ↦ q ^ h i) * t := by rfl

@[simp] theorem shiftCenters_apply {G : Type*} [Group G] (q : G) (h : ι → ℤ) (t : ι → G) (i : ι) :
    shiftCenters q h t i = q ^ h i * t i := by rfl

@[simp] theorem shiftCenters_zero {G : Type*} [Group G] (q : G) (t : ι → G) :
    shiftCenters q 0 t = t := by funext i; simp

@[simp] theorem shiftCenters_add {G : Type*} [Group G] (q : G) (h k : ι → ℤ) (t : ι → G) :
    shiftCenters q h (shiftCenters q k t) = shiftCenters q (h + k) t := by
  funext i
  simp [zpow_add, mul_assoc]

section Period

variable [Fintype ι] {N : Type*} [AddCommGroup N] (v : ι → N)
  (d : LinearMap.ker (Fintype.linearCombination ℤ v))
  (q : Rˣ) (t : ι → Rˣ) (h : ι → ℤ)

/-- The signed period of any relation changes by the inverse power given
by its pairing with the shift. -/
@[simp↓] theorem periodMap_shiftCenters (x : LinearMap.ker (Fintype.linearCombination ℤ v)) :
    periodMap v (shiftCenters q h t) (ofAdd x) =
      periodMap v t (ofAdd x) * q ^ (-(h ⬝ᵥ x.val)) := by
  rw [shiftCenters_def, periodMap_zpow_mul]

/-- The normal period is unchanged by a shift orthogonal to the relation. -/
theorem periodMap_shiftCenters_of_orthogonal (hd : h ⬝ᵥ d.val = 0) :
    periodMap v (shiftCenters q h t) (ofAdd d) = periodMap v t (ofAdd d) := by
  rw [periodMap_shiftCenters, hd, neg_zero, zpow_zero, mul_one]

/-- A shift pairing to one with the distinguished relation collapses
the normal period to one. -/
theorem periodMap_shiftCenters_eq_one (ht : periodMap v t (ofAdd d) = q)
    (hd : h ⬝ᵥ d.val = 1) : periodMap v (shiftCenters q h t) (ofAdd d) = 1 := by
  rw [periodMap_shiftCenters, hd, ht, zpow_neg_one, mul_inv_cancel]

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
    rw [periodMap_shiftCenters, sub_mul, Units.val_mul, mul_assoc,
      ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one,
      zpow_add, Units.val_mul]
  refine (Equiv.addRight k).forall_congr fun n ↦ ?_
  rw [Equiv.coe_addRight, ← he, (q ^ k).isUnit.mul_right_iff]

/-- For q of infinite order the orthogonality condition is necessary as
well as sufficient for a shift to preserve the normal period. -/
theorem periodMap_shiftCenters_eq_iff (hq : Function.Injective fun n : ℤ ↦ q ^ n) :
    periodMap v (shiftCenters q h t) (ofAdd d) = periodMap v t (ofAdd d) ↔
      h ⬝ᵥ d.val = 0 := by
  rw [periodMap_shiftCenters, mul_eq_left]
  simpa using (hq.eq_iff (a := -(h ⬝ᵥ d.val)) (b := 0))

end Period

/-- Scalar extension of centers commutes with the shift. -/
theorem map_shiftCenters {G G' : Type*} [Group G] [Group G'] (f : G →* G') (q : G)
    (t : ι → G) (h : ι → ℤ) :
    f ∘ shiftCenters q h t = shiftCenters (f q) h (f ∘ t) := by
  funext i
  simp

end TauCeti.SplitTorus
