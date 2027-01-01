/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Completion
public import QPainleve.ToricQConnection.Cyclic.Flag.Quotient
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Comap
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Ideal.Operations

/-!
# Cyclic flags on the completed lattice

The first quotient is unchanged by completion. Its comparison intertwines
the raw turns, so transporting the entire ordered flag preserves the
normalizing power of the quantum parameter, even for coincident values.
-/

public noncomputable section

open scoped Pointwise
open AdicCompletion LinearEquiv Submodule

namespace QPainleve.ToricQConnection.HasCyclicStep

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ}
    {L : Submodule R M} [Module S L] [IsScalarTower R S L] {t : S}
    (c : HasCyclicStep z F m a u v L) (h : F * z = smulOfUnit p * z * F)
    (ht : ∀ x : L, (t • x).val = z x.val) (hm : 0 < m)

local notation "I" => Ideal.span (singleton t : Set S)
local notation "W" => AdicCompletion I L
local notation "j" => LinearMap.restrictScalars R (of I L)
local notation "G" => completedTurn c h ht
local notation "Q" => LinearMap.range (completedParameter c h ht)
local notation "P" => L.Subquotient ((z ^ u * F ^ v) • L)

/-- Comparison from the original first quotient to the completed one. -/
def completedQuotientEquiv (hm : 0 < m) : P ≃ₗ[R] W ⧸ Q :=
  (quotEquivOfEq _ _ (show ((z ^ u * F ^ v) • L).comap L.subtype = (Q).comap j by
    ext x
    exact (c.of_mem_range_completedParameter_iff h ht hm x).symm)).trans
      ((j).quotientComapEquivOfSupEqTop _ (c.range_of_sup_range_completedParameter h ht hm))

local notation "E" => completedQuotientEquiv c h ht hm

@[simp] theorem completedQuotientEquiv_mk (x : L) :
    E (Submodule.Quotient.mk x) = Submodule.Quotient.mk (of I L x) := by
  rw [completedQuotientEquiv, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    LinearMap.quotientComapEquivOfSupEqTop_mk, LinearMap.restrictScalars_apply]

@[simp] theorem completedQuotientEquiv_symm_mk_of (x : L) :
    (E).symm (Submodule.Quotient.mk (of I L x)) = Submodule.Quotient.mk x :=
  (E).symm_apply_eq.mpr (c.completedQuotientEquiv_mk h ht hm x).symm

theorem range_completedParameter_le_comap_completedTurn :
    Q ≤ (Q).comap (G).toLinearMap := by
  rintro _ ⟨x, rfl⟩
  rw [mem_comap, LinearEquiv.coe_toLinearMap, completedTurn_completedParameter]
  exact (Q).smul_mem _ (LinearMap.mem_range_self _ _)

/-- The turn on the completed first quotient. -/
def completedQuotientTurn : Module.End R (W ⧸ Q) :=
  (Q).mapQ (Q) (G).toLinearMap (c.range_completedParameter_le_comap_completedTurn h ht)

@[simp] theorem completedQuotientTurn_mk (x : W) :
    c.completedQuotientTurn h ht (Submodule.Quotient.mk x) = Submodule.Quotient.mk (G x) := by
  rw [completedQuotientTurn, mapQ_apply, LinearEquiv.coe_toLinearMap]

/-- Comparison intertwines the actual operators, without any extra scalar. -/
theorem completedQuotientEquiv_quotientTurn (x : P) :
    E (c.quotientTurn h x) = c.completedQuotientTurn h ht (E x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [quotientTurn_mk, completedQuotientEquiv_mk, completedQuotientEquiv_mk,
    completedQuotientTurn_mk, completedTurn_of]
  exact congrArg (fun w : L ↦ Submodule.Quotient.mk (of I L w))
    (Subtype.ext (c.coe_turnEquiv y).symm)

/-- Reduction from the completed lattice into the original first quotient. -/
def firstReduction (hm : 0 < m) : W →ₗ[R] P :=
  (completedQuotientEquiv c h ht hm).symm.toLinearMap.comp (Q).mkQ

local notation "π" => firstReduction c h ht hm

@[simp] theorem firstReduction_of (x : L) :
    π (of I L x) = Submodule.Quotient.mk x := by
  rw [firstReduction, LinearMap.comp_apply, mkQ_apply, LinearEquiv.coe_toLinearMap,
    completedQuotientEquiv_symm_mk_of]

@[simp] theorem ker_firstReduction : LinearMap.ker π = Q := by
  rw [firstReduction, LinearEquiv.ker_comp, ker_mkQ]

theorem surjective_firstReduction : Function.Surjective π :=
  (E).symm.surjective.comp (Q).mkQ_surjective

theorem firstReduction_completedTurn (x : W) :
    π (G x) = c.quotientTurn h (π x) := by
  apply (E).injective
  simp only [firstReduction, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, mkQ_apply,
    completedQuotientEquiv_quotientTurn, apply_symm_apply, completedQuotientTurn_mk]

variable {r : ℕ} (b : Fin r → R) (d : Fin r → ℕ)

local notation "κ" => (a - 1) * ((m : ℤ) - 1) / 2
local notation "values" => fun i ↦ Units.val (p ^ κ) * b i
local notation "flags" => {A // IsScalarFlag (LinearEquiv.toLinearMap G) values d Q ⊤ A}

/-- Ordered flags above the completed parameter image correspond to
cyclic flags on the original lattice, with the same boundary values
and the same ranks on all the successive quotients. -/
def completedFlagEquiv :
    flags ≃ {C // HasCyclicFlag p z F m a u v b d L C} :=
  (LinearMap.scalarFlagSupMapEquiv π (T := (G).toLinearMap) (U := c.quotientTurn h)
    le_top (by rw [comap_bot, ker_firstReduction])
    (by rw [Submodule.map_top, LinearMap.range_eq_top.mpr (c.surjective_firstReduction h ht hm),
      sup_top_eq])
    bot_le (fun x _ ↦ by
      rw [mem_bot, sub_eq_zero, LinearEquiv.coe_toLinearMap, firstReduction_completedTurn])
    values d).trans (c.scalarFlagEquiv h b d)

local notation "D" => completedFlagEquiv c h ht hm b d

theorem completedFlagEquiv_apply (A : flags) (i) :
    (D A).val i = Subquotient.intermediate L ((z ^ u * F ^ v) • L) ((A.val i).map π) := by
  rw [completedFlagEquiv, Equiv.trans_apply, scalarFlagEquiv_apply,
    LinearMap.scalarFlagSupMapEquiv_apply, bot_sup_eq]

theorem completedFlagEquiv_symm_apply (C) (i) :
    ((D).symm C).val i = (((c.scalarFlagEquiv h b d).symm C).val i).comap π := by
  rw [completedFlagEquiv, Equiv.symm_trans_apply, LinearMap.scalarFlagSupMapEquiv_symm_apply]

/-- Every stage of a completed flag is detected on the original lattice
by taking the preimage under the canonical map to the completion. -/
@[simp] theorem coe_mem_completedFlagEquiv_iff (A : flags) (i) (x : L) :
    x.val ∈ (D A).val i ↔ of I L x ∈ A.val i := by
  have he : ((A.val i).map π).comap π = A.val i := by
    rw [comap_map_eq, ker_firstReduction, sup_eq_left.mpr ((A.property.mem_Icc i).1)]
  rw [completedFlagEquiv_apply, Subquotient.coe_mem_intermediate, ← firstReduction_of c h ht hm]
  exact SetLike.ext_iff.mp he _

/-- A representative modulo the coordinate suffices to test membership
in every stage, including the two endpoints. -/
theorem mem_completedFlagEquiv_symm_iff_of_val_eq (C) (i)
    {x : W} {y : L} (hy : x.val 1 = Submodule.Quotient.mk y) :
    x ∈ ((D).symm C).val i ↔ y.val ∈ C.val i := by
  have he := c.coe_mem_completedFlagEquiv_iff h ht hm b d ((D).symm C) i y
  rw [Equiv.apply_symm_apply] at he
  rw [he, completedFlagEquiv_symm_apply, mem_comap, mem_comap]
  have hx : x - of I L y ∈ (I • ⊤ : Submodule S W) := by
    simpa only [pow_one] using SModEq.sub_mem.mp
      (Ideal.FG.smodEq_of_eval_eq (n := 1)
        (show Ideal.FG I from Submodule.fg_span_singleton t) L hy)
  rw [mem_span_singleton_smul_top_iff] at hx
  obtain ⟨w, hw⟩ := hx
  have eq : π x = π (of I L y) := by
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_firstReduction, ← hw]
    exact c.smul_mem_range_completedParameter h ht hm w
  rw [eq]

@[simp] theorem of_mem_completedFlagEquiv_symm_iff (C) (i) (y : L) :
    of I L y ∈ ((D).symm C).val i ↔ y.val ∈ C.val i :=
  c.mem_completedFlagEquiv_symm_iff_of_val_eq h ht hm b d C i rfl

end QPainleve.ToricQConnection.HasCyclicStep
