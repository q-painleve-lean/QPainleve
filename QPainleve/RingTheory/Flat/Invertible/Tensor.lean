/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.RingTheory.Finiteness.Nakayama.Basic

/-! # Faithful flatness after cancelling an invertible factor -/

public section

open TensorProduct Module

variable {R L V W : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A finite flat module with faithful scalar action is faithfully flat. -/
theorem Module.FaithfullyFlat.of_finite_of_faithfulSMul
    [Module.Finite R W] [FaithfulSMul R W] [Flat R W] : FaithfullyFlat R W := by
  refine (FaithfullyFlat.iff_flat_and_ideal_smul_eq_top R W).mpr ⟨inferInstance, ?_⟩
  intro I h
  have ha := annihilator_eq_bot.mpr (inferInstance : FaithfulSMul R W)
  simpa only [ha, sup_bot_eq] using (I.smul_top_eq_top_iff_sup_annihilator_eq_top).mp h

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
