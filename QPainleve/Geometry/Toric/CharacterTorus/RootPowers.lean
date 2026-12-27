/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.RelationNorm
public import TauCeti.Geometry.Toric.Algebraic.Surface.Period.Map

/-!
# Root periods of pairs of toric centers

The signed inverse convention for periods turns subtraction on an equal ray
into a ratio and addition on opposite rays into an inverse product.
-/

public section

namespace TauCeti.SplitTorus

open TauCeti Multiplicative

variable {ι N : Type*} [Fintype ι] [AddCommGroup N] (v : ι → N)

local notation "V" => Fintype.linearCombination ℤ v

variable {R : Type*} [CommRing R] (t : ι → Rˣ) [DecidableEq ι]

/-- The signed period for a difference on coincident rays. -/
theorem periodMap_sub_single {i j : ι}
    (h : Pi.single i 1 - Pi.single j 1 ∈ (V).ker) :
    periodMap v t (ofAdd ⟨Pi.single i 1 - Pi.single j 1, h⟩) = t j / t i := by
  rw [periodMap_apply, toAdd_ofAdd, torusCharacter_sub, torusCharacter_single,
    torusCharacter_single, zpow_one, zpow_one, neg_div_neg_eq, inv_div_inv]

/-- The signed period for a sum on opposite rays. -/
theorem periodMap_add_single {i j : ι}
    (h : Pi.single i 1 + Pi.single j 1 ∈ (V).ker) :
    periodMap v t (ofAdd ⟨Pi.single i 1 + Pi.single j 1, h⟩) = (t i * t j)⁻¹ := by
  rw [periodMap_apply, toAdd_ofAdd, torusCharacter_add, torusCharacter_single,
    torusCharacter_single, zpow_one, zpow_one, neg_mul_neg, mul_inv]

end TauCeti.SplitTorus

namespace TauCeti.Toric.Fan

open TauCeti.SplitTorus Multiplicative QPainleve.Toric

variable {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Fintype ι]
  (b : Module.Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
  (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
    ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
  (s : ι → Φ.Ray)

local notation "v" => Ray.primitiveGenerator (Phi := Φ) ∘ s
local notation "p" => ZMod.val ∘ Equiv.symm u ∘ s
local notation "A" => Fintype.linearCombination ℤ (v)

variable {K : Type*} [Field K] (t : ι → Kˣ) (q : Kˣ)

/-- The root condition at a field-valued point, in positive cyclic order. -/
def AvoidsRootPowers : Prop :=
  ∀ x : (A).ker, relationNorm b u s hu x = 2 →
    ∀ n : ℤ, periodMap (v) t (ofAdd x) ≠ q ^ n

/-- Test avoidance on each norm-two relation and each integer power. -/
theorem avoidsRootPowers_iff :
    AvoidsRootPowers b u hu s t q ↔ ∀ x : (A).ker, relationNorm b u s hu x = 2 →
      ∀ n : ℤ, periodMap (v) t (ofAdd x) ≠ q ^ n := Iff.rfl

variable {b u hu s t q}

/-- On one ray the centers are in distinct `q`-orbits. -/
theorem AvoidsRootPowers.div_ne_zpow (h : AvoidsRootPowers b u hu s t q)
    {i j : ι} (hij : i ≠ j) (hv : (s i).primitiveGenerator = (s j).primitiveGenerator) (n : ℤ) :
    t j / t i ≠ q ^ n := by
  classical
  obtain ⟨hk, hx⟩ := sub_single_root_of_eq b (v) (p) hij hv
  rw [← periodMap_sub_single (v) t hk]
  exact h ⟨_, hk⟩ (by rw [relationNorm_apply]; exact hx) n

/-- On opposite rays one center avoids the `q`-orbit of the inverse of the other. -/
theorem AvoidsRootPowers.mul_ne_zpow (h : AvoidsRootPowers b u hu s t q)
    {i j : ι} (hij : i ≠ j) (hv : (s i).primitiveGenerator = -(s j).primitiveGenerator) (n : ℤ) :
    t i * t j ≠ q ^ n := by
  classical
  obtain ⟨hk, hx⟩ := add_single_root_of_neg b (v) (p) hij hv
  intro he
  apply h ⟨_, hk⟩ (by rw [relationNorm_apply]; exact hx) (-n)
  rw [periodMap_add_single (v) t hk, he, zpow_neg]

end TauCeti.Toric.Fan
