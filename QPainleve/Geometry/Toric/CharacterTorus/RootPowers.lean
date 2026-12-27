/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.RelationNorm
public import QPainleve.Geometry.Toric.CharacterTorus.PeriodMap

/-!
# Root periods of pairs of toric centers

The signed inverse convention for periods turns subtraction on an equal ray
into a ratio and addition on opposite rays into an inverse product.
-/

public section

namespace QPainleve.Toric

open TauCeti.SplitTorus Multiplicative

variable {N ι : Type*} [AddCommGroup N] [Fintype ι]
  (b : Module.Basis (Fin 2) ℤ N) (v : ι → N)

local notation "A" => Fintype.linearCombination ℤ v

variable {R : Type*} [CommRing R] (t : ι → Rˣ) (q : Rˣ)

/-- The geometric root condition in positive cyclic order. Requiring a unit
difference tests avoidance on every field fiber. -/
def AvoidsRootPowers : Prop :=
  ∀ x : (A).ker, relationNorm b v x = 2 →
    ∀ n : ℤ, IsUnit (((periodMap v t (ofAdd x) : Rˣ) : R) - ↑(q ^ n : Rˣ))

/-- Test avoidance on each norm-two relation and each integer power. -/
theorem avoidsRootPowers_iff :
    AvoidsRootPowers b v t q ↔ ∀ x : (A).ker, relationNorm b v x = 2 →
      ∀ n : ℤ, IsUnit (((periodMap v t (ofAdd x) : Rˣ) : R) - ↑(q ^ n : Rˣ)) := Iff.rfl

/-- Over a field the geometric condition is ordinary inequality of signed periods. -/
theorem avoidsRootPowers_iff_of_field {K : Type*} [Field K] (t : ι → Kˣ) (q : Kˣ) :
    AvoidsRootPowers b v t q ↔ ∀ x : (A).ker, relationNorm b v x = 2 →
      ∀ n : ℤ, periodMap v t (ofAdd x) ≠ q ^ n := by
  simp only [avoidsRootPowers_iff, isUnit_iff_ne_zero, sub_ne_zero, ne_eq, Units.val_inj]

variable {b v t q}

/-- For centers on the same ray, the ratio differs from each multiplier power by a unit. -/
theorem AvoidsRootPowers.isUnit_div_sub_zpow (h : AvoidsRootPowers b v t q)
    {i j : ι} (hij : i ≠ j) (hv : v i = v j) (n : ℤ) :
    IsUnit (((t j / t i : Rˣ) : R) - ↑(q ^ n : Rˣ)) := by
  classical
  obtain ⟨hk, hx⟩ := sub_single_root_of_eq b v (chargeAngle b ∘ v) hij hv
  rw [← periodMap_sub_single v t hk]
  exact h ⟨_, hk⟩ (by rw [relationNorm_apply]; exact hx) n

/-- On opposite rays the product differs from every power by a unit.
Inverting both units preserves unit differences. -/
theorem AvoidsRootPowers.isUnit_mul_sub_zpow (h : AvoidsRootPowers b v t q)
    {i j : ι} (hij : i ≠ j) (hv : v i = -v j) (n : ℤ) :
    IsUnit (((t i * t j : Rˣ) : R) - ↑(q ^ n : Rˣ)) := by
  classical
  obtain ⟨hk, hx⟩ := add_single_root_of_neg b v (chargeAngle b ∘ v) hij hv
  have hh := h ⟨_, hk⟩ (by rw [relationNorm_apply]; exact hx) (-n)
  rw [periodMap_add_single v t hk, zpow_neg] at hh
  have he := ((t i * t j).isUnit.mul hh).mul (q ^ n).isUnit
  rw [mul_sub, Units.mul_inv, sub_mul, one_mul, mul_assoc, Units.inv_mul, mul_one] at he
  simpa only [neg_sub] using he.neg

variable [Nontrivial R]

/-- At every nontrivial point a unit difference excludes equality of periods. -/
theorem AvoidsRootPowers.ne_zpow (h : AvoidsRootPowers b v t q) (x : (A).ker)
    (hx : relationNorm b v x = 2) (n : ℤ) :
    periodMap v t (ofAdd x) ≠ q ^ n := by
  intro he
  exact (h x hx n).ne_zero (sub_eq_zero.mpr (congrArg Units.val he))

/-- On one ray the centers are in distinct `q`-orbits. -/
theorem AvoidsRootPowers.div_ne_zpow (h : AvoidsRootPowers b v t q)
    {i j : ι} (hij : i ≠ j) (hv : v i = v j) (n : ℤ) :
    t j / t i ≠ q ^ n := by
  intro he
  exact (h.isUnit_div_sub_zpow hij hv n).ne_zero (sub_eq_zero.mpr (congrArg Units.val he))

/-- On opposite rays one center avoids the `q`-orbit of the inverse of the other. -/
theorem AvoidsRootPowers.mul_ne_zpow (h : AvoidsRootPowers b v t q)
    {i j : ι} (hij : i ≠ j) (hv : v i = -v j) (n : ℤ) :
    t i * t j ≠ q ^ n := by
  intro he
  exact (h.isUnit_mul_sub_zpow hij hv n).ne_zero (sub_eq_zero.mpr (congrArg Units.val he))

end QPainleve.Toric
