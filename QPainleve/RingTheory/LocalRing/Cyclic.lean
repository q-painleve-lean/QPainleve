/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Detecting generators over a local ring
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
