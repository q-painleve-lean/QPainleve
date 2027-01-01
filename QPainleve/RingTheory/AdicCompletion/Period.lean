/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdicCompletion.Rescale
import QPainleve.LinearAlgebra.End.PowerFactorization
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# Periodic operators on principal completions

If an injective operator rescales the parameter by a unit and a full
period has precisely the parameter image, its extension has the same
two properties. We first divide the period by the parameter on the
original module, where the quotient is an automorphism.
-/

public noncomputable section

open AdicCompletion LinearEquiv

namespace LinearMap

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    {z : S} {q : Rˣ} {f : Module.End R M} {m : ℕ}
    (h : ∀ x, f (z • x) = (q : R) • z • f x)
    (hz : IsSMulRegular M z) (hf : Function.Injective f)
    (hp : LinearMap.range (f ^ m) = LinearMap.range (Algebra.lsmul R R M z))

local notation "I" => Ideal.span (singleton z : Set S)
local notation "F" => mapFiltered f (LinearMap.mem_pow_smul_top_of_rescale h)

include hz hf hp in
/-- On the completion a full period is still multiplication by the
parameter composed with an automorphism. -/
theorem exists_equiv_mapFiltered_pow_eq_smul :
    ∃ e : AdicCompletion I M ≃ₗ[R] AdicCompletion I M, ∀ x, ((F) ^ m) x = z • e x := by
  obtain ⟨e, he, hc⟩ := Module.End.exists_equiv_pow_eq_smul_of_range_pow_eq_range_lsmul h hz hf hp
  rw [← Units.val_pow_eq_pow_val] at hc
  refine ⟨equivFiltered e (LinearEquiv.mem_pow_smul_top_iff_of_rescale hc), fun x ↦ ?_⟩
  apply AdicCompletion.ext
  intro n
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [val_mapFiltered_pow_of_eq _ _ hy.symm, he, val_smul_apply, equivFiltered_apply,
    val_mapFiltered_of_eq _ _ hy.symm, LinearEquiv.coe_toLinearMap, Submodule.Quotient.mk_smul]

include hz hf hp in
/-- The full period image on the completion is the parameter image. -/
theorem range_mapFiltered_pow_eq_range_lsmul :
    LinearMap.range ((F) ^ m) = LinearMap.range (Algebra.lsmul R R (AdicCompletion I M) z) := by
  obtain ⟨e, he⟩ := exists_equiv_mapFiltered_pow_eq_smul h hz hf hp
  exact Module.End.range_pow_eq_range_of_apply (g := Algebra.lsmul R R _ z) e he

include hz hf hp in
/-- Regularity of the parameter makes the extended operator injective. -/
theorem injective_mapFiltered_of_period (hm : 0 < m) :
    Function.Injective F := by
  obtain ⟨e, he⟩ := exists_equiv_mapFiltered_pow_eq_smul h hz hf hp
  exact Module.End.injective_of_pow_apply (g := Algebra.lsmul R R _ z) e he hz.adicCompletion hm

end LinearMap
