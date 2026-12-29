/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Generators and residue-field duals over a local ring
-/

public section

open LinearMap Module Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a local ring the maps to the residue field detect any generating
family of a finite module. -/
theorem IsLocalRing.span_eq_top_iff_residueField_ext [IsLocalRing R] [Module.Finite R M]
    (s : Set M) :
    span R s = ⊤ ↔ ∀ f : M →ₗ[R] IsLocalRing.ResidueField R,
      (∀ x ∈ s, f x = 0) → f = 0 := by
  constructor
  · intro hs f hf
    rw [← ker_eq_top, ← top_le_iff, ← hs]
    exact span_le.mpr hf
  · intro h
    let k := IsLocalRing.ResidueField R
    rw [← Submodule.Quotient.subsingleton_iff,
      ← IsLocalRing.subsingleton_tensorProduct (R := R), ← subsingleton_dual_iff k,
      ← (LinearMap.liftBaseChangeEquiv (R := R) (M := M ⧸ span R s)
        (N := k) k).toEquiv.subsingleton_congr]
    refine subsingleton_of_forall_eq 0 fun f ↦ ?_
    apply (LinearMap.cancel_right (span R s).mkQ_surjective).mp
    rw [LinearMap.zero_comp]
    apply h
    intro x hx
    rw [comp_apply, show (span R s).mkQ x = 0 by
      rw [← mem_ker, ker_mkQ]; exact subset_span hx, map_zero]

namespace IsLocalRing

variable [IsLocalRing R]

local notation "κ" => ResidueField R

variable (h : ∀ r ∈ maximalIdeal R, ∀ x : M, r • x = 0)
include h

/-- Modules annihilated by the maximal ideal are sums of copies of the residue field. -/
theorem isSemisimpleModule_of_maximalIdeal_smul_eq_zero : IsSemisimpleModule R M := by
  have ht : Module.IsTorsionBySet R M (maximalIdeal R) := fun x a ↦ h a a.property x
  let := Ideal.Quotient.field (maximalIdeal R)
  let := ht.module
  exact ht.isSemisimpleModule_iff.mp inferInstance

/-- The residue dual detects vanishing without a finite generation hypothesis. -/
theorem subsingleton_linearMap_residueField_iff :
    Subsingleton (M →ₗ[R] κ) ↔ Subsingleton M := by
  have ht : Module.IsTorsionBySet R M (maximalIdeal R) := fun x a ↦ h a a.property x
  let : Module κ M := ht.module
  have : IsScalarTower R κ M := ht.isScalarTower
  exact (LinearMap.extendScalarsOfSurjectiveEquiv (R := R) (S := κ) (M := M) (N := κ)
    residue_surjective).toEquiv.subsingleton_congr.trans (Module.subsingleton_dual_iff κ)

end IsLocalRing
