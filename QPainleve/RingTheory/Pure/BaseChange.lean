/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import QPainleve.RingTheory.Pure.Basic

/-!
# Faithfully flat descent of purity

Purity of a linear map can be tested after faithfully flat base change.
For submodules the test uses the inclusion of the extended submodule.
-/

public section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable {S : Type*} [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]

/-- A linear map is pure if and only if its faithfully flat base change is pure. -/
@[simp] theorem LinearMap.isPure_baseChange_iff {N : Type*} [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} : (f.baseChange S).IsPure ↔ f.IsPure := by
  refine ⟨fun h ↦ isPure_iff.mpr ?_, fun h ↦ h.baseChange S⟩
  intro P _ _
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective R S, lTensor_lTensor_comm]
  simp only [coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.comp_injective,
    EquivLike.injective_comp]
  exact (h.restrictScalars (R := R)).lTensor_injective P

/-- Purity of an inclusion can be checked on the extended submodule. -/
@[simp] theorem Submodule.isPure_subtype_baseChange_iff {U : Submodule R M} :
    (U.baseChange S).subtype.IsPure (M := ↥(U.baseChange S)) ↔ U.subtype.IsPure :=
  ⟨fun h ↦ (LinearMap.isPure_baseChange_iff (S := S)).mp
    (h.comp (Submodule.toBaseChange.toLinearEquiv S U).isPure), isPure_subtype_baseChange S⟩
