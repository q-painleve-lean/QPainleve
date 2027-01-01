/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Restriction
public import QPainleve.RingTheory.AdicCompletion.Period
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.Algebra.Group.Action.Pow

/-!
# The turn and parameter of a cyclic lattice after completion

The lattice can have a nontrivial intersection of all its translates.
The completed turn and parameter act on the completion without a choice
of splitting. They recover the original first quotient.
-/

public noncomputable section

open scoped Pointwise
open AdicCompletion LinearEquiv Submodule
open LinearMap (mem_pow_smul_top_of_rescale)

namespace QPainleve.ToricQConnection.HasCyclicStep

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ}
    {L : Submodule R M} [Module S L] [IsScalarTower R S L] {t : S}
    (c : HasCyclicStep z F m a u v L) (h : F * z = smulOfUnit p * z * F)
    (ht : ∀ x : L, (t • x).val = z x.val)

local notation "I" => Ideal.span (singleton t : Set S)
local notation "W" => AdicCompletion I L
local notation "j" => LinearMap.restrictScalars R (of I L)

/-- The degree-one operator on the completed lattice. -/
def completedParameter (c : HasCyclicStep z F m a u v L)
    (h : F * z = smulOfUnit p * z * F) (ht : ∀ x : L, (t • x).val = z x.val) :
    Module.End R W :=
  mapFiltered c.parameterMap (mem_pow_smul_top_of_rescale (c.parameterMap_smul h ht))

/-- The invertible degree-zero operator on the completed lattice. -/
def completedTurn (c : HasCyclicStep z F m a u v L)
    (h : F * z = smulOfUnit p * z * F) (ht : ∀ x : L, (t • x).val = z x.val) :
    W ≃ₗ[R] W :=
  equivFiltered c.turnEquiv (mem_pow_smul_top_iff_of_rescale (c.turnEquiv_smul h ht))

local notation "T" => completedParameter c h ht
local notation "G" => completedTurn c h ht

@[simp] theorem completedParameter_of (x : L) :
    T (of I L x) = of I L (c.parameterMap x) := by
  rw [completedParameter, mapFiltered_of]

@[simp] theorem completedTurn_of (x : L) :
    G (of I L x) = of I L (c.turnEquiv x) := by
  rw [completedTurn, equivFiltered_of]

@[simp] theorem completedTurn_symm_of (x : L) :
    (G).symm (of I L x) = of I L (c.turnEquiv.symm x) := by
  rw [completedTurn, equivFiltered_symm_of]

theorem completedParameter_smul (x : W) :
    T (t • x) = (↑(p ^ v) : R) • t • T x :=
  mapFiltered_smul_of_rescale (c.parameterMap_smul h ht) x

theorem completedTurn_smul (x : W) :
    G (t • x) = (↑(p ^ (m : ℤ)) : R) • t • G x := by
  rw [completedTurn, equivFiltered_apply, equivFiltered_apply]
  exact mapFiltered_smul_of_rescale (f := c.turnEquiv.toLinearMap) (c.turnEquiv_smul h ht) x

/-- The completed operators satisfy the quantum torus relation. -/
theorem completedTurn_completedParameter (x : W) :
    G (T x) = (p : R) • T (G x) := by
  rw [completedTurn, equivFiltered_apply, equivFiltered_apply]
  exact mapFiltered_comp_apply_eq_smul (f := c.turnEquiv.toLinearMap)
    (mem_pow_smul_top_of_rescale (f := c.turnEquiv.toLinearMap) (c.turnEquiv_smul h ht))
    (mem_pow_smul_top_of_rescale (c.parameterMap_smul h ht)) (c.turnEquiv_parameterMap h) x

theorem injective_completedParameter (hm : 0 < m) :
    Function.Injective T :=
  injective_mapFiltered_of_period (c.parameterMap_smul h ht) (isSMulRegular_of_coe_smul ht)
    c.injective_parameterMap (c.range_parameterMap_pow_eq h ht) hm

/-- A full period on the completion has precisely the coordinate image. -/
theorem range_completedParameter_pow :
    LinearMap.range ((T) ^ m) = LinearMap.range (Algebra.lsmul R R W t) :=
  range_mapFiltered_pow_eq_range_lsmul (c.parameterMap_smul h ht) (isSMulRegular_of_coe_smul ht)
    c.injective_parameterMap (c.range_parameterMap_pow_eq h ht)

theorem smul_mem_range_completedParameter (hm : 0 < m) (x : W) :
    t • x ∈ LinearMap.range T := by
  have he : t • x ∈ LinearMap.range ((T) ^ m) := by
    rw [range_completedParameter_pow]
    exact ⟨x, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ'] at he
  exact LinearMap.range_comp_le_range _ _ he

/-- Representatives from the original lattice fill the completion
modulo the first parameter image. -/
theorem range_of_sup_range_completedParameter (hm : 0 < m) :
    LinearMap.range j ⊔ LinearMap.range T = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨y, w, rfl⟩ := exists_eq_of_add_smul x
  exact add_mem_sup (LinearMap.mem_range_self j y) (c.smul_mem_range_completedParameter h ht hm w)

/-- The completed parameter detects exactly the original first step. -/
theorem of_mem_range_completedParameter_iff (hm : 0 < m) (x : L) :
    of I L x ∈ LinearMap.range T ↔ x.val ∈ (z ^ u * F ^ v) • L := by
  rw [← c.mem_range_parameterMap_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (y.val 1)
    have hx := val_mapFiltered_of_eq _ (mem_pow_smul_top_of_rescale
      (c.parameterMap_smul h ht)) hw.symm
    change (T y).val 1 = _ at hx
    rw [hy, of_apply, mkQ_apply, Submodule.Quotient.eq, pow_one,
      mem_span_singleton_smul_top_iff] at hx
    obtain ⟨y, hy⟩ := hx
    have hm' : x - c.parameterMap w ∈ LinearMap.range (c.parameterMap ^ m) := by
      rw [range_parameterMap_pow_eq c h ht]
      exact ⟨y, hy⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ'] at hm'
    exact ((LinearMap.range c.parameterMap).sub_mem_iff_left
      (LinearMap.mem_range_self _ w)).mp (LinearMap.range_comp_le_range _ _ hm')
  · rintro ⟨y, rfl⟩
    exact ⟨of I L y, c.completedParameter_of h ht y⟩

local notation "δ" => v * u * ((m : ℤ) * ((m : ℤ) - 1) / 2) +
  (m : ℤ) * a * (v * (v - 1) / 2)

@[simp] theorem completedTurn_zpow_of (k : ℤ) (x : L) :
    ((G) ^ k) (of I L x) = of I L ((c.turnEquiv ^ k) x) :=
  (TauCeti.apply_zpow_smul (f := of I L) (a := c.turnEquiv) (b := G)
    (fun y ↦ (c.completedTurn_of h ht y).symm) k x).symm

@[simp] theorem completedParameter_pow_of (k : ℕ) (x : L) :
    ((T) ^ k) (of I L x) = of I L ((c.parameterMap ^ k) x) := by
  rw [completedParameter, mapFiltered_pow_of]

/-- On the completion, the full period is multiplication by the coordinate
times the same scalar and integer turn power as on the original lattice. -/
theorem completedParameter_pow_apply (x : W) :
    ((T) ^ m) x = (↑(p ^ δ) : R) • t • ((G) ^ v) x := by
  apply AdicCompletion.ext
  intro n
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [completedParameter, val_mapFiltered_pow_of_eq _ _ hy.symm,
    c.parameterMap_pow_apply h ht, val_smul_apply, val_smul_apply, completedTurn,
    val_equivFiltered_zpow_of_eq _ _ hy.symm, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul]

end QPainleve.ToricQConnection.HasCyclicStep
