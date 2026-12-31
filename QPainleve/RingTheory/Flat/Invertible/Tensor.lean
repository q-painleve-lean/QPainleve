/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Faithful flatness after cancelling an invertible factor -/

public section

open TensorProduct Module

variable {R L V W : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Faithful flatness descends through tensoring with an invertible module. -/
theorem Module.FaithfullyFlat.of_invertible_tensorProduct
    [Module.Invertible R L] [FaithfullyFlat R W]
    (e : L ⊗[R] V ≃ₗ[R] W) : FaithfullyFlat R V := by
  rw [FaithfullyFlat.iff_flat_and_lTensor_reflects_triviality]
  refine ⟨Flat.of_linearEquiv ((Invertible.leftCancelEquiv V
    (Invertible.linearEquiv R L)).symm.trans (e.lTensor (Dual R L))), ?_⟩
  intro N _ _ _
  apply (FaithfullyFlat.subsingleton_tensorProduct_iff_right R W).mp
  exact ((TensorProduct.assoc R L V N).symm.trans (e.rTensor N)).symm.subsingleton
