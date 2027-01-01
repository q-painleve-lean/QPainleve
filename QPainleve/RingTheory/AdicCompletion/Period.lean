/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdicCompletion.Rescale
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.Algebra.Group.Action.Basic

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

variable {R S M : Type*} [Semiring R] [CommRing S] [SMul R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    {z : S} {q : Rˣ} {f : Module.End R M} {m : ℕ}
    (h : ∀ x, f (z • x) = (q : R) • z • f x)
    (hz : IsSMulRegular M z) (hf : Function.Injective f)

local instance : SMulCommClass S R M := TauCeti.smulCommClass_of_isScalarTower S
local instance {I : Ideal S} : SMulCommClass S R (AdicCompletion I M) :=
  TauCeti.smulCommClass_of_isScalarTower S

section

variable {I : Ideal S}
local notation "W" => AdicCompletion I M

/-- A factorization by a scalar and a map with a specified action on
finite residues extends with that same action on the completion. -/
theorem mapFiltered_pow_eq_comp_of_val
    (hfilt : ∀ n : ℕ, ∀ x ∈ ((I) ^ n • ⊤ : Submodule S M), f x ∈ ((I) ^ n • ⊤ : Submodule S M))
    {e : M → M} {E : Module.End R W} (he : ∀ x, (f ^ m) x = z • e x)
    (hE : ∀ {n : ℕ} {x : W} {y : M}, x.val n = Submodule.Quotient.mk y →
      (E x).val n = Submodule.Quotient.mk (e y)) :
    f.mapFiltered hfilt ^ m = (DistribSMul.toLinearMap R W z).comp E := by
  apply LinearMap.ext
  intro x
  apply AdicCompletion.ext_of_val_mk x
  intro n y hy
  rw [val_mapFiltered_pow_of_eq _ _ hy, he, LinearMap.comp_apply, DistribSMul.toLinearMap_apply,
    val_smul_apply, hE hy, Submodule.Quotient.mk_smul]

/-- A supplied filtered automorphism remains the factor after completion. -/
theorem mapFiltered_pow_eq_comp_equivFiltered
    (hfilt : ∀ n : ℕ, ∀ x ∈ ((I) ^ n • ⊤ : Submodule S M), f x ∈ ((I) ^ n • ⊤ : Submodule S M))
    {e : M ≃ₗ[R] M}
    (he : ∀ n : ℕ, ∀ x, e x ∈ ((I) ^ n • ⊤ : Submodule S M) ↔ x ∈ ((I) ^ n • ⊤ : Submodule S M))
    (hp : ∀ x, (f ^ m) x = z • e x) :
    f.mapFiltered hfilt ^ m =
      (DistribSMul.toLinearMap R W z).comp (e.equivFiltered he).toLinearMap := by
  apply mapFiltered_pow_eq_comp_of_val hfilt hp
  intro n x y hy
  rw [LinearEquiv.coe_toLinearMap, equivFiltered_apply, val_mapFiltered_of_eq _ _ hy,
    LinearEquiv.coe_toLinearMap]

end

local notation "I" => Ideal.span (singleton z : Set S)
local notation "W" => AdicCompletion I M

variable (hp : LinearMap.range (f ^ m) = LinearMap.range (DistribSMul.toLinearMap R M z))
local notation "F" => mapFiltered f (Function.mem_pow_smul_top_of_rescale h)

include hz hf hp in
/-- On the completion a full period is still multiplication by the
parameter composed with an automorphism. -/
theorem exists_equiv_mapFiltered_pow_eq_smul :
    ∃ e : W ≃ₗ[R] W, (F) ^ m = (DistribSMul.toLinearMap R W z).comp e.toLinearMap := by
  obtain ⟨e, he, hc⟩ :=
    Module.End.exists_equiv_pow_eq_smul_of_range_pow_eq_range_distribSMulToLinearMap h hz hf hp
  rw [← Units.val_pow_eq_pow_val] at hc
  exact ⟨_, mapFiltered_pow_eq_comp_equivFiltered (Function.mem_pow_smul_top_of_rescale h)
    (Equiv.mem_pow_smul_top_iff_of_rescale (e := e.toEquiv) hc) he⟩

include hz hf hp in
/-- The full period image on the completion is the parameter image. -/
theorem range_mapFiltered_pow_eq_range_distribSMulToLinearMap :
    LinearMap.range ((F) ^ m) = LinearMap.range (DistribSMul.toLinearMap R W z) := by
  obtain ⟨e, he⟩ := exists_equiv_mapFiltered_pow_eq_smul h hz hf hp
  rw [he, LinearEquiv.range_comp]

include hz hf hp in
/-- Regularity of the parameter makes the extended operator injective. -/
theorem injective_mapFiltered_of_period (hm : 0 < m) :
    Function.Injective F := by
  obtain ⟨e, he⟩ := exists_equiv_mapFiltered_pow_eq_smul h hz hf hp
  apply Module.End.injective_of_iterate_injective hm.ne'
  rw [he]
  exact hz.adicCompletion.comp e.injective

end LinearMap
