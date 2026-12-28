/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic
public import Mathlib.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Length

/-! # Simultaneous restriction modulo powers of a scalar -/

public noncomputable section

open scoped Pointwise
open LinearMap

namespace Submodule.Subquotient

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : ι → Submodule R M) (z : R)

local notation "U" => (⨅ i, P i)
local notation "D" => (LinearMap.pi fun i ↦ inclusion (iInf_le P i))

/-- Every tuple lifts modulo `z` precisely when the image of the common
intersection spans the product together with its multiples by `z`. -/
theorem surjective_restriction_smul_iff :
    Function.Surjective (restriction P (fun i ↦ z • P i)) ↔
      LinearMap.range D ⊔ z • (⊤ : Submodule R (∀ i, P i)) = ⊤ := by
  constructor
  · intro hs
    refine eq_top_iff'.mpr fun y ↦ ?_
    obtain ⟨x, hx⟩ := hs (fun i ↦ Quotient.mk (y i))
    have h (i : ι) : ∃ t : P i, z • t = y i - D x i := by
      have hi := congrFun hx.symm i
      rw [restriction_apply, mk_eq_mk_iff] at hi
      obtain ⟨t, ht, he⟩ := (mem_smul_pointwise_iff_exists _ z (P i)).mp hi
      exact ⟨⟨t, ht⟩, Subtype.ext he⟩
    choose t ht using h
    exact mem_sup.mpr ⟨D x, ⟨x, rfl⟩, z • t, smul_mem_pointwise_smul _ _ _ mem_top,
      funext fun i ↦ by rw [Pi.add_apply, Pi.smul_apply, ht, add_sub_cancel]⟩
  · intro hs y
    choose t ht using fun i ↦ Quotient.mk_surjective _ (y i)
    obtain ⟨_, ⟨x, rfl⟩, w, hw, heq⟩ := mem_sup.mp (eq_top_iff'.mp hs t)
    obtain ⟨u, _, rfl⟩ := (mem_smul_pointwise_iff_exists _ z _).mp hw
    refine ⟨x, funext fun i ↦ ?_⟩
    rw [restriction_apply, ← ht, eq_comm, mk_eq_mk_iff, ← heq, Pi.add_apply, Pi.smul_apply]
    change ((D x i + z • u i - D x i : P i) : M) ∈ z • P i
    rw [add_sub_cancel_left]
    exact smul_mem_pointwise_smul _ _ _ (u i).prop

/-- Simultaneous lifting to first order suffices at every order, even for
an infinite family of submodules and a zero divisor. -/
theorem surjective_restriction_pow_smul
    (hs : Function.Surjective (restriction P (fun i ↦ z • P i))) (k : ℕ) :
    Function.Surjective (restriction P (fun i ↦ z ^ k • P i)) := by
  rw [surjective_restriction_smul_iff] at hs ⊢
  rw [← ideal_span_singleton_smul] at hs ⊢
  rw [← Ideal.span_singleton_pow]
  exact sup_pow_smul_top_eq_top hs k

/-- An injective scalar commutes with the intersection of a nonempty family.
For the empty family exactness requires surjectivity on the ambient module. -/
theorem exact_smul_restriction (hz : Function.Injective fun x : M ↦ z • x)
    (he : Nonempty ι ∨ Function.Surjective fun x : M ↦ z • x) :
    Function.Exact (LinearMap.lsmul R ↥U z) (restriction P (fun i ↦ z • P i)) := by
  rw [LinearMap.exact_iff, ker_restriction, ← TauCeti.comap_subtype_map_lsmul]
  simp_rw [← map_lsmul_eq_smul]
  rcases he with hi | hs
  · rw [map_iInf _ hz]
  · rw [map_iInf_of_ker_le (f := LinearMap.lsmul R M z) hs
      ((ker_eq_bot.mpr hz).le.trans bot_le)]

variable (hz : Function.Injective fun x : M ↦ z • x)
    (he : Nonempty ι ∨ Function.Surjective fun x : M ↦ z • x)
    (hs : Function.Surjective (restriction P (fun i ↦ z • P i)))

/-- The order-`k` quotient of the intersection computes all individual
order-`k` quotients at once, given simultaneous lifting to first order. -/
def quotSMulTopEquivPi (hz : Function.Injective fun x : M ↦ z • x)
    (he : Nonempty ι ∨ Function.Surjective fun x : M ↦ z • x)
    (hs : Function.Surjective (restriction P (fun i ↦ z • P i))) (k : ℕ) :
    QuotSMulTop (z ^ k) ↥U ≃ₗ[R] ∀ i, (P i).Subquotient (z ^ k • P i) :=
  have hex := exact_smul_restriction P (z ^ k) (by rw [← smul_iterate]; exact hz.iterate k)
    (he.imp_right fun h ↦ by rw [← smul_iterate]; exact h.iterate k)
  (quotEquivOfEq _ _ ((TauCeti.range_lsmul_eq_smul_top (z ^ k)).symm.trans
    hex.linearMap_ker_eq.symm)).trans
      ((restriction P _).quotKerEquivOfSurjective (surjective_restriction_pow_smul P z hs k))

@[simp]
theorem quotSMulTopEquivPi_mk (k : ℕ) (x : ↥U) (i : ι) :
    quotSMulTopEquivPi P z hz he hs k (Quotient.mk x) i =
      Quotient.mk (⟨x.val, (mem_iInf _).mp x.prop i⟩ : P i) := by
  rw [quotSMulTopEquivPi, LinearEquiv.trans_apply, quotEquivOfEq_mk]
  exact restriction_apply _ _ _ _

end Submodule.Subquotient
