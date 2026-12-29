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

/-- An invertible scalar action on the source induces an invertible action on Ext. -/
theorem bijective_smul_of_isIso_left {R : Type*} [Ring R] {C : Type*} [Category* C]
    [Abelian C] [Linear R C] [HasExt.{w} C] (M N : C) (n : ℕ) {r : R}
    (h : IsIso (r • 𝟙 M)) :
    Function.Bijective (r • · : Ext.{w} M N n → Ext.{w} M N n) := by
  convert! (isExtEquivFor_of_isIso (F := N) (r • 𝟙 M)).bijective n using 1
  exact funext fun x ↦ (mk₀_smul_id_comp r x).symm

end CategoryTheory.Abelian.Ext
