/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import TauCeti.Algebra.Homology.Ext.EquivFor.Basic

/-! # Invertible scalar actions on Ext -/

public section

namespace CategoryTheory.Abelian.Ext

universe w

/-- The linear comparison in degree zero recovers the original morphism. -/
@[simp] theorem linearEquiv₀_mk₀ {R : Type*} [Ring R] {C : Type*} [Category* C]
    [Abelian C] [Linear R C] [HasExt.{w} C] {M N : C} (f : M ⟶ N) :
    linearEquiv₀ (R := R) (mk₀.{w} f) = f :=
  (mk₀_bijective _ _).1 (mk₀_linearEquiv₀_apply _)

/-- An invertible scalar action on the source induces an invertible action on Ext. -/
theorem bijective_smul_of_isIso_left {R : Type*} [Ring R] {C : Type*} [Category* C]
    [Abelian C] [Linear R C] [HasExt.{w} C] (M N : C) (n : ℕ) {r : R}
    (h : IsIso (r • 𝟙 M)) :
    Function.Bijective (r • · : Ext.{w} M N n → Ext.{w} M N n) := by
  convert! (isExtEquivFor_of_isIso (F := N) (r • 𝟙 M)).bijective n using 1
  exact funext fun x ↦ (mk₀_smul_id_comp r x).symm

/-- A scalar invertible on the source and zero on the target forces orthogonality. -/
theorem subsingleton_of_isIso_smul_left_of_smul_right_eq_zero
    {R : Type*} [Ring R] {C : Type*} [Category* C] [Abelian C] [Linear R C] [HasExt.{w} C]
    {M N : C} {r : R} (hM : IsIso (r • 𝟙 M)) (hN : r • 𝟙 N = 0) (n : ℕ) :
    Subsingleton (Ext.{w} M N n) := by
  refine ⟨fun a b ↦ (bijective_smul_of_isIso_left M N n hM).injective ?_⟩
  exact (smul_eq_zero_of_smul_id_eq_zero hN a).trans (smul_eq_zero_of_smul_id_eq_zero hN b).symm

end CategoryTheory.Abelian.Ext
