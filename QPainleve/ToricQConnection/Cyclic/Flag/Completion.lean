/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Subquotient.Completion
public import QPainleve.ToricQConnection.Cyclic.Flag.Quotient
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Comap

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
local notation "G" => completedTurn c h ht
local notation "Q" => LinearMap.range (completedParameter c h ht)
local notation "π" => firstReduction c h ht hm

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

@[simp] theorem completedFlagEquiv_apply (A : flags) (i) :
    (D A).val i = Subquotient.intermediate L ((z ^ u * F ^ v) • L) ((A.val i).map π) := by
  rw [completedFlagEquiv, Equiv.trans_apply, scalarFlagEquiv_apply,
    LinearMap.scalarFlagSupMapEquiv_apply, bot_sup_eq]

@[simp] theorem completedFlagEquiv_symm_apply (C) (i) :
    ((D).symm C).val i = (((c.scalarFlagEquiv h b d).symm C).val i).comap π := by
  rw [completedFlagEquiv, Equiv.symm_trans_apply, LinearMap.scalarFlagSupMapEquiv_symm_apply]

/-- Every stage of a completed flag is detected on the original lattice
by taking the preimage under the canonical map to the completion. -/
@[simp↓] theorem coe_mem_completedFlagEquiv_iff (A : flags) (i) (x : L) :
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
  simp only [completedFlagEquiv_symm_apply, scalarFlagEquiv_symm_apply, mem_comap,
    c.firstReduction_of_val_eq h ht hm hy, mk_mem_iccOrderIsoQuotientOfMapEq_iff]

theorem of_mem_completedFlagEquiv_symm_iff (C) (i) (y : L) :
    of I L y ∈ ((D).symm C).val i ↔ y.val ∈ C.val i :=
  c.mem_completedFlagEquiv_symm_iff_of_val_eq h ht hm b d C i rfl

end QPainleve.ToricQConnection.HasCyclicStep
