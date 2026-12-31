/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.RingTheory.Finiteness.Nakayama.Basic
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-! # Faithful flatness after cancelling an invertible factor -/

public section

open TensorProduct Module

variable {R L V W : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- If tensoring a finite module with a line gives a faithful flat module,
then the original module is faithfully flat. -/
theorem Module.FaithfullyFlat.of_invertible_tensorProduct
    [Module.Invertible R L] [Module.Finite R V] [FaithfulSMul R W] [Flat R W]
    (e : L ⊗[R] V ≃ₗ[R] W) : FaithfullyFlat R V := by
  rw [FaithfullyFlat.iff_flat_and_ideal_smul_eq_top]
  refine ⟨Flat.of_linearEquiv ((Invertible.leftCancelEquiv V
    (Invertible.linearEquiv R L)).symm.trans (e.lTensor (Dual R L))), ?_⟩
  have ha : annihilator R V = ⊥ := by
    refine le_bot_iff.mp ?_
    rw [← annihilator_eq_bot.mpr (inferInstance : FaithfulSMul R W)]
    refine le_trans ?_ (e.toLinearMap.annihilator_le_of_surjective e.surjective)
    intro r hr
    exact (Module.isTorsionBy_iff_mem_annihilator R _).mp
      (TauCeti.isTorsionBy_tensorProduct_right (R := R) (M := L)
        ((Module.isTorsionBy_iff_mem_annihilator R _).mpr hr))
  intro I h
  simpa only [ha, sup_bot_eq] using (I.smul_top_eq_top_iff_sup_annihilator_eq_top).mp h
