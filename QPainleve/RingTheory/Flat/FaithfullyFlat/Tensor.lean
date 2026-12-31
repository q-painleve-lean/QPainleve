/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Faithful flatness after cancelling a faithfully flat factor -/

public section

open TensorProduct Module

variable {R L V W : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Faithful flatness descends through tensoring with a faithfully flat module. -/
theorem Module.FaithfullyFlat.of_tensorProduct_of_faithfullyFlat_left
    [FaithfullyFlat R L] [FaithfullyFlat R W]
    (e : L ⊗[R] V ≃ₗ[R] W) : FaithfullyFlat R V := by
  have : FaithfullyFlat R (L ⊗[R] V) := FaithfullyFlat.of_linearEquiv R W e
  rw [FaithfullyFlat.iff_flat_and_lTensor_reflects_triviality]
  constructor
  · refine Flat.iff_lTensor_preserves_injective_linearMap.mpr fun _ _ _ _ _ _ f hf ↦ ?_
    have h := (FaithfullyFlat.lTensor_injective_iff_injective R (L ⊗[R] V) f).mpr hf
    rw [LinearMap.lTensor_tensor, LinearMap.coe_comp, LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, EquivLike.comp_injective,
      EquivLike.injective_comp, FaithfullyFlat.lTensor_injective_iff_injective] at h
    exact h
  · intro N _ _ _
    apply (FaithfullyFlat.subsingleton_tensorProduct_iff_right R (L ⊗[R] V)).mp
    exact (TensorProduct.assoc R L V N).subsingleton
