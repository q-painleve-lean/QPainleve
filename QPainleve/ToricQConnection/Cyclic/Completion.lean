/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Restriction
public import QPainleve.RingTheory.AdicCompletion.Rescale
import QPainleve.RingTheory.AdicCompletion.Filtered.Quotient
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import QPainleve.LinearAlgebra.End.Power.Factorization
import QPainleve.Algebra.Regular.SMul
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
open LinearMap (mem_pow_smul_top_of_rescale mapFiltered mapFiltered_of mapFiltered_pow_of
  mapFiltered_smul_of_rescale mapFiltered_comp_apply_eq_smul)

namespace QPainleve.ToricQConnection.HasCyclicStep

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ}
    {L : Submodule R M} [Module S L] [IsScalarTower R S L] {t : S}
    (c : HasCyclicStep z F m a u v L) (h : F * z = smulOfUnit p * z * F)
    (ht : ∀ x : L, (t • x).val = z x.val)

local notation "I" => Ideal.span (singleton t : Set S)
local notation "W" => AdicCompletion I L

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

theorem completedParameter_eq_mapFiltered :
    T = mapFiltered c.parameterMap (mem_pow_smul_top_of_rescale (c.parameterMap_smul h ht)) :=
  by rfl

theorem completedTurn_eq_equivFiltered :
    G = equivFiltered c.turnEquiv (mem_pow_smul_top_iff_of_rescale (c.turnEquiv_smul h ht)) :=
  by rfl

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

local notation "δ" => v * u * ((m : ℤ) * ((m : ℤ) - 1) / 2) +
  (m : ℤ) * a * (v * (v - 1) / 2)

@[simp] theorem completedTurn_zpow_of (k : ℤ) (x : L) :
    ((G) ^ k) (of I L x) = of I L ((c.turnEquiv ^ k) x) :=
  (TauCeti.apply_zpow_smul (f := of I L) (a := c.turnEquiv) (b := G)
    (fun y ↦ (c.completedTurn_of h ht y).symm) k x).symm

@[simp] theorem completedParameter_pow_of (k : ℕ) (x : L) :
    ((T) ^ k) (of I L x) = of I L ((c.parameterMap ^ k) x) := by
  rw [completedParameter, mapFiltered_pow_of]

/-- A residue of the completed parameter iterate can be evaluated
on any representative of the input at the same precision. -/
theorem val_completedParameter_pow_of_eq (k : ℕ) {n : ℕ} {x : W} {y : L}
    (hy : x.val n = Submodule.Quotient.mk y) :
    (((T) ^ k) x).val n = Submodule.Quotient.mk ((c.parameterMap ^ k) y) :=
  LinearMap.val_mapFiltered_pow_of_eq
    (mem_pow_smul_top_of_rescale (c.parameterMap_smul h ht)) k hy

/-- Positive and negative turns preserve each finite precision. -/
theorem val_completedTurn_zpow_of_eq (k : ℤ) {n : ℕ} {x : W} {y : L}
    (hy : x.val n = Submodule.Quotient.mk y) :
    (((G) ^ k) x).val n = Submodule.Quotient.mk ((c.turnEquiv ^ k) y) :=
  val_equivFiltered_zpow_of_eq
    (mem_pow_smul_top_iff_of_rescale (c.turnEquiv_smul h ht)) k hy

/-- On the completion, the full period is multiplication by the coordinate
times the same scalar and integer turn power as on the original lattice. -/
theorem completedParameter_pow_apply (x : W) :
    ((T) ^ m) x = (↑(p ^ δ) : R) • t • ((G) ^ v) x := by
  apply AdicCompletion.ext_of_val_mk x
  intro n y hy
  rw [c.val_completedParameter_pow_of_eq h ht m hy, c.parameterMap_pow_apply h ht,
    val_smul_apply, val_smul_apply, c.val_completedTurn_zpow_of_eq h ht v hy,
    Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]

private theorem completedParameter_pow_eq_lsmul (x : W) :
    ((T) ^ m) x = Algebra.lsmul R R W t ((smulOfUnit (p ^ δ) * (G) ^ v : W ≃ₗ[R] W) x) := by
  rw [c.completedParameter_pow_apply h ht, Algebra.lsmul_apply, smul_comm (↑(p ^ δ) : R) t]
  rfl

theorem injective_completedParameter (hm : 0 < m) :
    Function.Injective T :=
  (T).injective_of_pow_apply (g := Algebra.lsmul R R W t)
    (smulOfUnit (p ^ δ) * (G) ^ v).injective (c.completedParameter_pow_eq_lsmul h ht)
    (Subtype.val_injective.isSMulRegular_of_comp_smul z.injective ht).adicCompletion hm

/-- A full period on the completion has precisely the coordinate image. -/
theorem range_completedParameter_pow :
    LinearMap.range ((T) ^ m) = LinearMap.range (Algebra.lsmul R R W t) :=
  (T).range_pow_eq_range_of_apply (g := Algebra.lsmul R R W t)
    (smulOfUnit (p ^ δ) * (G) ^ v).surjective (c.completedParameter_pow_eq_lsmul h ht)

include h ht in
/-- The first coordinate layer lies in the parameter image. -/
theorem smul_top_le_range_parameterMap (hm : 0 < m) :
    ((I) ^ 1 • ⊤ : Submodule S L).restrictScalars R ≤ LinearMap.range c.parameterMap := by
  rw [pow_one]
  exact Module.End.smul_top_le_range_of_range_lsmul_le_range_pow
    (c.range_parameterMap_pow_eq h ht).ge hm

/-- The same containment holds after completion. -/
theorem smul_top_le_range_completedParameter (hm : 0 < m) :
    ((I) ^ 1 • ⊤ : Submodule S W).restrictScalars R ≤ LinearMap.range T := by
  rw [pow_one]
  exact Module.End.smul_top_le_range_of_range_lsmul_le_range_pow
    (c.range_completedParameter_pow h ht).ge hm

theorem smul_mem_range_completedParameter (hm : 0 < m) (x : W) :
    t • x ∈ LinearMap.range T := by
  apply c.smul_top_le_range_completedParameter h ht hm
  rw [pow_one]
  change t • x ∈ ((I) • ⊤ : Submodule S W)
  exact (mem_span_singleton_smul_top_iff).mpr ⟨x, rfl⟩

local notation "filtered" => mem_pow_smul_top_of_rescale (parameterMap_smul c h ht)

/-- Representatives from the original lattice fill the completion
modulo the first parameter image. -/
theorem range_of_sup_range_completedParameter_eq_top (hm : 0 < m) :
    LinearMap.range ((of I L).restrictScalars R) ⊔ LinearMap.range T = ⊤ :=
  c.parameterMap.range_of_sup_range_mapFiltered_eq_top filtered
    (Submodule.fg_span_singleton t) (c.smul_top_le_range_completedParameter h ht hm)

/-- The completed parameter detects exactly the original first step. -/
theorem of_mem_range_completedParameter_iff (hm : 0 < m) (x : L) :
    of I L x ∈ LinearMap.range T ↔ x.val ∈ (z ^ u * F ^ v) • L :=
  (c.parameterMap.of_mem_range_mapFiltered_iff filtered
    (c.smul_top_le_range_parameterMap h ht hm) x).trans (c.mem_range_parameterMap_iff x)

end QPainleve.ToricQConnection.HasCyclicStep
