/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.PeriodLocalization
public import QPainleve.Geometry.Toric.Algebraic.Surface.Period.Map
public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Roots
public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Transport
import QPainleve.Algebra.Ring.Units
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Root periods of pairs of toric centers

The signed inverse convention for periods turns subtraction on an equal ray
into a ratio and addition on opposite rays into an inverse product.
-/

public section

namespace QPainleve.Toric

universe u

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

open QPainleve.CharacterTorus.Period in
/-- On the norm-two locus the character localization encodes precisely
infinite order of the null period and avoidance of all its powers. -/
theorem admissible_iff_avoidsRootPowers (d : (A).ker) {K : Type*} [Field K] (t : ι → Kˣ) :
    Admissible d (relationRoots (hN := ⟨b⟩) v) (periodMap v t) ↔
      ¬ IsOfFinOrder (periodMap v t (ofAdd d)) ∧
        AvoidsRootPowers b v t (periodMap v t (ofAdd d)) := by
  rw [admissible_iff, avoidsRootPowers_iff_of_field]
  simp only [mem_relationRoots_iff (hN := ⟨b⟩) v b, Subgroup.mem_zpowers_iff, not_exists, ne_comm]

variable {b v t q}

/-- Root avoidance is preserved by arbitrary changes of coefficient ring. -/
theorem AvoidsRootPowers.map (h : AvoidsRootPowers b v t q) {S : Type*} [CommRing S]
    (f : R →+* S) :
    AvoidsRootPowers b v (fun j ↦ Units.map (f : R →* S) (t j)) (Units.map (f : R →* S) q) := by
  intro x hx n
  have he := (h x hx n).map f
  rw [map_sub] at he
  rw [periodMap_map, MonoidHom.comp_apply, ← map_zpow]
  exact he

/-- It suffices to test the signed root periods at every field-valued point.
This includes rings with nilpotents and fields of positive characteristic. -/
theorem avoidsRootPowers_iff_forall_field {R : Type u} [CommRing R] (t : ι → Rˣ) (q : Rˣ) :
    AvoidsRootPowers b v t q ↔ ∀ (K : Type u) [Field K] (f : R →+* K),
      ∀ x : (A).ker, relationNorm b v x = 2 → ∀ n : ℤ,
        periodMap v (fun j ↦ Units.map (f : R →* K) (t j)) (ofAdd x) ≠
          Units.map (f : R →* K) q ^ n := by
  refine ⟨fun h K _ f ↦ (avoidsRootPowers_iff_of_field b v _ _).mp (h.map f), ?_⟩
  intro hf x hx n
  by_contra hn
  obtain ⟨m, hm, ha⟩ := exists_max_ideal_of_mem_nonunits hn
  let := Ideal.Quotient.field m
  let f := Ideal.Quotient.mk m
  have he := hf (R ⧸ m) f x hx n
  apply he
  rw [periodMap_map, MonoidHom.comp_apply, ← map_zpow, ← Units.val_inj, ← sub_eq_zero]
  have heq := (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  rw [map_sub] at heq
  exact heq

/-- For centers on the same ray, the ratio differs from each multiplier power by a unit. -/
theorem AvoidsRootPowers.isUnit_div_sub_zpow (h : AvoidsRootPowers b v t q)
    {i j : ι} (hij : i ≠ j) (hv : v i = v j) (n : ℤ) :
    IsUnit (((t j / t i : Rˣ) : R) - ↑(q ^ n : Rˣ)) := by
  rw [← periodMap_labelDifference v hv t]
  exact h _ ((mem_relationRoots_iff (hN := ⟨b⟩) v b _).mp
    (sameRayRoots_subset (hN := ⟨b⟩) v (labelDifference_mem_sameRayRoots v hv hij))) n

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

/-- Inverting the coordinate on an opposite ray also separates all translates. -/
theorem AvoidsRootPowers.isUnit_sub_translates_inv {z : Rˣ} (h : AvoidsRootPowers b v t z)
    {i j : ι} (hij : i ≠ j) (hv : v i = -v j) (m n : ℤ) :
    IsUnit ((↑(t i * z ^ m) : R) - ↑((t j)⁻¹ * z ^ n)) := by
  apply Units.isUnit_mul_zpow_sub_mul_zpow
  rw [div_inv_eq_mul]
  exact h.isUnit_mul_sub_zpow hij hv (n - m)

section Nontrivial

variable [Nontrivial R]

/-- At every nontrivial point a unit difference excludes equality of periods. -/
theorem AvoidsRootPowers.ne_zpow (h : AvoidsRootPowers b v t q) (x : (A).ker)
    (hx : relationNorm b v x = 2) (n : ℤ) :
    periodMap v t (ofAdd x) ≠ q ^ n := by
  intro he
  exact (h x hx n).ne_zero (sub_eq_zero.mpr (congrArg Units.val he))

/-- Under root avoidance a relation of power period outside the radical
has norm at least four. The norm is assumed positive semidefinite. -/
theorem AvoidsRootPowers.four_le_relationNorm (hG : AvoidsRootPowers b v t q)
    (hv : ∀ i, ¬ ∃ w, 2 • w = v i) (hQ : ∀ y, 0 ≤ relationNorm b v y)
    (x : (A).ker) (hx : x ∉ (relationNorm b v).radical)
    {n : ℤ} (hp : periodMap v t (ofAdd x) = q ^ n) : 4 ≤ relationNorm b v x := by
  have hn : relationNorm b v x ≠ 0 := by
    intro he
    apply hx
    rw [QuadraticMap.radical_eq_ker_polarBilin_of_isAddTorsionFree]
    refine (LinearMap.BilinForm.apply_apply_same_eq_zero_iff (relationNorm b v).polarBilin
      (fun y ↦ ?_) ⟨(relationNorm b v).isSymm_polarBilin.eq⟩).mp ?_
    · rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul]
      exact add_nonneg (hQ y) (hQ y)
    · rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, he, smul_zero]
  have hne : relationNorm b v x ≠ 2 := fun he ↦ hG.ne_zpow x he n hp
  obtain ⟨k, hk⟩ := even_relationNorm b v hv x
  have := hQ x
  omega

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

end Nontrivial

/-- The root exclusion condition is invariant under every integral charge
coordinate change, including the reflection used by duality. -/
theorem avoidsRootPowers_comp_linearEquiv_iff {N' : Type*} [AddCommGroup N']
    (b : Module.Basis (Fin 2) ℤ N) (v : ι → N)
    (e : N ≃ₗ[ℤ] N') (c : Module.Basis (Fin 2) ℤ N')
    {R : Type*} [CommRing R] (t : ι → Rˣ) (q : Rˣ) :
    AvoidsRootPowers c (e ∘ v) t q ↔ AvoidsRootPowers b v t q := by
  have hs : Function.Surjective (relationNormEquiv b v e c) :=
    (relationNormEquiv b v e c).toEquiv.surjective
  rw [avoidsRootPowers_iff, avoidsRootPowers_iff, hs.forall]
  simp only [QuadraticMap.IsometryEquiv.map_app, periodMap_apply, toAdd_ofAdd,
    relationNormEquiv_apply]

end QPainleve.Toric
