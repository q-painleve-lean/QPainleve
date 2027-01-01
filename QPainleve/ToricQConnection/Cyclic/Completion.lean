/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Restriction
public import QPainleve.Algebra.Module.Submodule.IntModule
public import QPainleve.RingTheory.AdicCompletion.Rescale
import QPainleve.RingTheory.AdicCompletion.Period
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import QPainleve.LinearAlgebra.End.Scalar
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.Algebra.Group.Action.Basic

/-!
# The turn and parameter of a cyclic lattice after completion

The lattice can have a nontrivial intersection of all its translates.
The completed turn and parameter act on the completion without a choice
of splitting. They recover the original first quotient.

Over a semiring, a submodule need not inherit additive inverses. The integer
action used here is automatic over a ring. In general it is supplied by
`Module.compHom L (Int.castRingHom S)` from the action of the ring of definition.
Using `Submodule.addCommGroupOfIntModule` keeps the additive group of the lattice
definitionally compatible with the one inherited over a coefficient ring.
-/

public noncomputable section

open scoped Pointwise
open AdicCompletion LinearEquiv Submodule
open Function (mem_pow_smul_top_of_rescale)
open Equiv (mem_pow_smul_top_iff_of_rescale)
open LinearMap (mapFiltered mapFiltered_of mapFiltered_pow_of
  mapFiltered_smul_of_rescale mapFiltered_comp_apply_eq_smul)

namespace QPainleve.ToricQConnection.HasCyclicStep

variable {R S M : Type*} [CommSemiring R] [CommRing S] [SMul R S]
    [AddCommGroup M] [Module R M] {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ}
    {L : Submodule R M} [Module S L] [IsScalarTower R S L] {t : S}
    (c : HasCyclicStep z F m a u v L) (h : F * z = smulOfUnit p * z * F)
    (ht : ∀ x : L, (t • x).val = z x.val)

variable [Module ℤ L]

attribute [local instance] Submodule.addCommGroupOfIntModule

local notation "I" => Ideal.span (singleton t : Set S)
local notation "W" => AdicCompletion I L

local instance : SMulCommClass S R L := TauCeti.smulCommClass_of_isScalarTower S
local instance : SMulCommClass S R W := TauCeti.smulCommClass_of_isScalarTower S

/-- The degree-one operator on the completed lattice. -/
def completedParameter (c : HasCyclicStep z F m a u v L)
    (h : F * z = smulOfUnit p * z * F) (ht : ∀ x : L, (t • x).val = z x.val) :
    Module.End R W :=
  mapFiltered c.parameterMap (mem_pow_smul_top_of_rescale (c.parameterMap_smul h ht))

/-- The invertible degree-zero operator on the completed lattice. -/
def completedTurn (c : HasCyclicStep z F m a u v L)
    (h : F * z = smulOfUnit p * z * F) (ht : ∀ x : L, (t • x).val = z x.val) :
    W ≃ₗ[R] W :=
  equivFiltered c.turnEquiv
    (mem_pow_smul_top_iff_of_rescale (e := c.turnEquiv.toEquiv) (c.turnEquiv_smul h ht))

local notation "T" => completedParameter c h ht
local notation "G" => completedTurn c h ht

theorem completedParameter_eq_mapFiltered :
    T = mapFiltered c.parameterMap (mem_pow_smul_top_of_rescale (c.parameterMap_smul h ht)) :=
  by rfl

theorem completedTurn_eq_equivFiltered :
    G = equivFiltered c.turnEquiv
      (mem_pow_smul_top_iff_of_rescale (e := c.turnEquiv.toEquiv) (c.turnEquiv_smul h ht)) :=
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
  mapFiltered_smul_of_rescale (mem_pow_smul_top_of_rescale (c.parameterMap_smul h ht))
    (c.parameterMap_smul h ht) x

theorem completedTurn_smul (x : W) :
    G (t • x) = (↑(p ^ (m : ℤ)) : R) • t • G x := by
  rw [completedTurn, equivFiltered_apply, equivFiltered_apply]
  exact mapFiltered_smul_of_rescale (f := c.turnEquiv.toLinearMap)
    (mem_pow_smul_top_of_rescale (c.turnEquiv_smul h ht)) (c.turnEquiv_smul h ht) x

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
    ((G) ^ k) (of I L x) = of I L ((c.turnEquiv ^ k) x) := by
  rw [completedTurn, equivFiltered_zpow_of]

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
    (mem_pow_smul_top_iff_of_rescale (e := c.turnEquiv.toEquiv)
      (c.turnEquiv_smul h ht)) k hy

/-- The full period factors through the same corrected turn on the completion. -/
theorem completedParameter_pow_eq_comp :
    (T) ^ m = (DistribSMul.toLinearMap R W t).comp (smulOfUnit (p ^ δ) * (G) ^ v).toLinearMap := by
  rw [completedParameter_eq_mapFiltered]
  refine LinearMap.mapFiltered_pow_eq_comp_of_val (m := m)
    (mem_pow_smul_top_of_rescale (c.parameterMap_smul h ht))
    (e := (smulOfUnit (p ^ δ) * c.turnEquiv ^ v : L ≃ₗ[R] L))
    (E := (smulOfUnit (p ^ δ) * (G) ^ v : W ≃ₗ[R] W).toLinearMap)
    ?_ ?_
  · intro x
    rw [c.parameterMap_pow_eq_comp h ht, LinearMap.comp_apply, DistribSMul.toLinearMap_apply,
      LinearEquiv.coe_toLinearMap]
  intro n x y hy
  change ((↑(p ^ δ) : R) • ((G) ^ v) x).val n =
    Submodule.Quotient.mk ((↑(p ^ δ) : R) • (c.turnEquiv ^ v) y)
  rw [val_smul_apply, c.val_completedTurn_zpow_of_eq h ht v hy, Submodule.Quotient.mk_smul]

/-- On the completion, the full period is multiplication by the coordinate
times the same scalar and integer turn power as on the original lattice. -/
theorem completedParameter_pow_apply (x : W) :
    ((T) ^ m) x = (↑(p ^ δ) : R) • t • ((G) ^ v) x := by
  rw [completedParameter_pow_eq_comp, LinearMap.comp_apply, DistribSMul.toLinearMap_apply,
    ← smul_comm t (↑(p ^ δ) : R)]
  rfl

theorem injective_completedParameter (hm : 0 < m) :
    Function.Injective T := by
  rw [completedParameter_eq_mapFiltered]
  exact LinearMap.injective_mapFiltered_of_period (c.parameterMap_smul h ht)
    (Function.Injective.of_comp (show Function.Injective (Subtype.val ∘ (t • ·) : L → M) by
      rw [show (Subtype.val ∘ (t • ·) : L → M) = z ∘ Subtype.val from funext ht]
      exact z.injective.comp Subtype.val_injective))
    c.injective_parameterMap (c.range_parameterMap_pow_eq_range_lsmul h ht) hm

/-- A full period on the completion has precisely the coordinate image. -/
theorem range_completedParameter_pow_eq_range_lsmul :
    LinearMap.range ((T) ^ m) = LinearMap.range (DistribSMul.toLinearMap R W t) := by
  rw [c.completedParameter_pow_eq_comp h ht, LinearEquiv.range_comp]

/-- The first coordinate layer lies in the completed parameter image. -/
theorem smul_top_le_range_completedParameter (hm : 0 < m) :
    ((I) ^ 1 • ⊤ : Submodule S W).restrictScalars R ≤ LinearMap.range T := by
  rw [pow_one]
  exact Module.End.smul_top_le_range_of_range_lsmul_le_range_pow
    (c.range_completedParameter_pow_eq_range_lsmul h ht).ge hm

theorem smul_mem_range_completedParameter (hm : 0 < m) (x : W) :
    t • x ∈ LinearMap.range T := by
  apply c.smul_top_le_range_completedParameter h ht hm
  rw [pow_one]
  change t • x ∈ ((I) • ⊤ : Submodule S W)
  exact (mem_span_singleton_smul_top_iff).mpr ⟨x, rfl⟩

end QPainleve.ToricQConnection.HasCyclicStep
