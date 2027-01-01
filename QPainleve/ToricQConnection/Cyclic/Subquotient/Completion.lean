/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Completion
public import QPainleve.ToricQConnection.Cyclic.Subquotient.Turn
import QPainleve.RingTheory.AdicCompletion.Filtered.Quotient
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.Algebra.Group.Action.Basic

/-! # The first cyclic quotient and its turn after completion -/

public noncomputable section

open scoped Pointwise
open AdicCompletion LinearEquiv Submodule

namespace QPainleve.ToricQConnection.HasCyclicStep

section

variable {R S M : Type*} [CommSemiring R] [CommRing S] [SMul R S]
    [AddCommGroup M] [Module R M] {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ}
    {L : Submodule R M} [Module S L] [IsScalarTower R S L] {t : S}
    (c : HasCyclicStep z F m a u v L) (h : F * z = smulOfUnit p * z * F)
    (ht : ∀ x : L, (t • x).val = z x.val)

local instance : SMulCommClass S R L := TauCeti.smulCommClass_of_isScalarTower S

variable [Module ℤ L]

attribute [local instance] Submodule.addCommGroupOfIntModule

local notation "I" => Ideal.span (singleton t : Set S)
local notation "W" => AdicCompletion I L
local notation "filtered" =>
  Function.mem_pow_smul_top_of_rescale (parameterMap_smul c h ht)
local notation "G" => completedTurn c h ht
local notation "Q" => LinearMap.range (completedParameter c h ht)

/-- Representatives from the original lattice fill the completion
modulo the first parameter image. -/
theorem range_of_sup_range_completedParameter_eq_top (hm : 0 < m) :
    LinearMap.range ((of I L).restrictScalars R) ⊔ Q = ⊤ := by
  exact range_of_sup_eq_top_of_pow_smul_top_le (Submodule.fg_span_singleton t)
    (c.smul_top_le_range_completedParameter h ht hm)

/-- The completed parameter detects exactly the original first step. -/
theorem of_mem_range_completedParameter_iff (hm : 0 < m) (x : L) :
    of I L x ∈ Q ↔ x.val ∈ (z ^ u * F ^ v) • L := by
  rw [completedParameter_eq_mapFiltered]
  exact (c.parameterMap.of_mem_range_mapFiltered_iff filtered
    (c.smul_top_le_range_parameterMap h ht hm) x).trans (c.mem_range_parameterMap_iff x)

/-- The completed turn preserves the parameter image in both directions. -/
theorem map_range_completedParameter_completedTurn :
    (Q).map (G).toLinearMap = Q := by
  refine (smulOfUnit p * (G) : W ≃ₗ[R] W).map_range_of_intertwine (G)
    (c.completedParameter h ht) (c.completedParameter h ht) ?_
  intro x
  change c.completedParameter h ht ((p : R) • (G) x) = (G) (c.completedParameter h ht x)
  rw [_root_.map_smul, completedTurn_completedParameter]

theorem range_completedParameter_le_comap_completedTurn :
    Q ≤ (Q).comap (G).toLinearMap :=
  map_le_iff_le_comap.mp (c.map_range_completedParameter_completedTurn h ht).le

end

variable {R S M : Type*} [CommRing R] [CommRing S] [SMul R S]
    [AddCommGroup M] [Module R M] {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ}
    {L : Submodule R M} [Module S L] [IsScalarTower R S L] {t : S}
    (c : HasCyclicStep z F m a u v L) (h : F * z = smulOfUnit p * z * F)
    (ht : ∀ x : L, (t • x).val = z x.val) (hm : 0 < m)

local instance : SMulCommClass S R L := TauCeti.smulCommClass_of_isScalarTower S

local notation "I" => Ideal.span (singleton t : Set S)
local notation "W" => AdicCompletion I L
local notation "filtered" =>
  Function.mem_pow_smul_top_of_rescale (parameterMap_smul c h ht)
local notation "G" => completedTurn c h ht
local notation "Q" => LinearMap.range (completedParameter c h ht)
local notation "P" => L.Subquotient ((z ^ u * F ^ v) • L)

-- Rewrite the opaque parameter and its range once, together with the
-- representative formula, so the equivalence needs no final transport.
private def completedQuotientEquivWithMk (hm : 0 < m) :
    {e : P ≃ₗ[R] W ⧸ Q // ∀ x : L,
      e (Submodule.Quotient.mk x) = Submodule.Quotient.mk (of I L x)} := by
  have hc := c.smul_top_le_range_completedParameter h ht hm
  rw [completedParameter_eq_mapFiltered] at hc ⊢
  refine ⟨(quotEquivOfEq _ _ (show ((z ^ u * F ^ v) • L).comap L.subtype =
      LinearMap.range c.parameterMap by
    ext x
    exact (c.mem_range_parameterMap_iff x).symm)).trans
      (c.parameterMap.quotientRangeMapFilteredEquiv filtered (Submodule.fg_span_singleton t)
        (c.smul_top_le_range_parameterMap h ht hm) hc), ?_⟩
  intro x
  erw [LinearEquiv.trans_apply, quotEquivOfEq_mk, LinearMap.quotientRangeMapFilteredEquiv_mk]

/-- Comparison from the original first quotient to the completed one. -/
def completedQuotientEquiv (hm : 0 < m) : P ≃ₗ[R] W ⧸ Q :=
  (c.completedQuotientEquivWithMk h ht hm).val

local notation "E" => completedQuotientEquiv c h ht hm

@[simp] theorem completedQuotientEquiv_mk (x : L) :
    E (Submodule.Quotient.mk x) = Submodule.Quotient.mk (of I L x) :=
  (c.completedQuotientEquivWithMk h ht hm).property x

/-- The turn on the completed first quotient. -/
def completedQuotientTurn : Module.End R (W ⧸ Q) :=
  (Q).mapQ (Q) (G).toLinearMap (c.range_completedParameter_le_comap_completedTurn h ht)

@[simp] theorem completedQuotientTurn_mk (x : W) :
    c.completedQuotientTurn h ht (Submodule.Quotient.mk x) = Submodule.Quotient.mk (G x) := by
  rw [completedQuotientTurn, mapQ_apply, LinearEquiv.coe_toLinearMap]

/-- Comparison intertwines the actual operators, without any extra scalar. -/
@[simp] theorem completedQuotientEquiv_quotientTurn (x : P) :
    E (c.quotientTurn h x) = c.completedQuotientTurn h ht (E x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [quotientTurn_mk, completedQuotientEquiv_mk, completedQuotientEquiv_mk,
    completedQuotientTurn_mk, completedTurn_of]
  exact congrArg (fun w : L ↦ Submodule.Quotient.mk (of I L w))
    (Subtype.ext (c.coe_turnEquiv y).symm)

/-- The turn on the completed quotient is invertible for every period. -/
theorem completedQuotientTurn_bijective : Function.Bijective (c.completedQuotientTurn h ht) := by
  exact (Submodule.Quotient.equiv (Q) (Q) (G)
    (c.map_range_completedParameter_completedTurn h ht)).bijective

/-- Reduction from the completed lattice into the original first quotient. -/
def firstReduction (hm : 0 < m) : W →ₗ[R] P :=
  (completedQuotientEquiv c h ht hm).symm.toLinearMap.comp (Q).mkQ

local notation "π" => firstReduction c h ht hm

theorem firstReduction_def :
    π = (E).symm.toLinearMap.comp (Q).mkQ := by rfl

@[simp] theorem completedQuotientEquiv_firstReduction (x : W) :
    E (π x) = Submodule.Quotient.mk x :=
  (E).apply_symm_apply _

@[simp] theorem completedQuotientEquiv_symm_mk (x : W) :
    (E).symm (Submodule.Quotient.mk x) = π x := by rfl

@[simp] theorem firstReduction_of (x : L) :
    π (of I L x) = Submodule.Quotient.mk x := by
  apply (E).injective
  rw [completedQuotientEquiv_firstReduction, completedQuotientEquiv_mk]

@[simp] theorem ker_firstReduction : LinearMap.ker π = Q := by
  rw [firstReduction, LinearEquiv.ker_comp, ker_mkQ]

/-- A representative modulo the first coordinate layer determines
the original cyclic quotient class of an arbitrary completed vector. -/
theorem firstReduction_of_val_eq {x : W} {y : L} (hy : x.val 1 = Submodule.Quotient.mk y) :
    π x = Submodule.Quotient.mk y := by
  apply (E).injective
  rw [completedQuotientEquiv_firstReduction, completedQuotientEquiv_mk, Submodule.Quotient.eq]
  exact sub_of_mem_of_val_eq (Submodule.fg_span_singleton t)
    (c.smul_top_le_range_completedParameter h ht hm) hy

theorem surjective_firstReduction : Function.Surjective π :=
  (E).symm.surjective.comp (Q).mkQ_surjective

@[simp] theorem firstReduction_completedTurn (x : W) :
    π (G x) = c.quotientTurn h (π x) := by
  apply (E).injective
  rw [completedQuotientEquiv_firstReduction, completedQuotientEquiv_quotientTurn,
    completedQuotientEquiv_firstReduction, completedQuotientTurn_mk]

end QPainleve.ToricQConnection.HasCyclicStep
