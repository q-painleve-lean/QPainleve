/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.RingTheory.Finiteness.Nakayama.Basic

/-! # Faithful flatness of finite modules -/

public section

open Module

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

/-- A finite flat module with faithful scalar action is faithfully flat. -/
theorem Module.FaithfullyFlat.of_finite_of_faithfulSMul
    [Module.Finite R W] [FaithfulSMul R W] [Flat R W] : FaithfullyFlat R W := by
  refine (FaithfullyFlat.iff_flat_and_ideal_smul_eq_top R W).mpr ⟨inferInstance, ?_⟩
  intro I h
  have ha := annihilator_eq_bot.mpr (inferInstance : FaithfulSMul R W)
  simpa only [ha, sup_bot_eq] using (I.smul_top_eq_top_iff_sup_annihilator_eq_top).mp h
