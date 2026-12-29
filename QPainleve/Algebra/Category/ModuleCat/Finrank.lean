/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import TauCeti.CategoryTheory.ObjectProperty.AdditiveFunction
import TauCeti.Algebra.Category.ModuleCat.Finrank

/-! # Finrank as an additive function on finite modules -/

public section

open CategoryTheory

universe u

/-- Finrank, viewed as an integer, is additive on finite modules. -/
theorem ModuleCat.isAdditiveOn_finrank (R : Type*) [Ring R] [StrongRankCondition R]
    [HasRankNullity.{u} R] :
    (isFG.{u} R).IsAdditiveOn (fun M ↦ (Module.finrank R M : ℤ)) := by
  rw [ObjectProperty.isAdditiveOn_iff]
  intro S hS _ h _
  have : Module.Finite R S.X₂ := h
  rw [hS.moduleCat_finrank_eq_add, Nat.cast_add]
