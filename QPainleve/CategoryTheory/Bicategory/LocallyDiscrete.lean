/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid

/-! # Locally discrete bicategories are locally groupoidal -/

public section

open CategoryTheory CategoryTheory.Bicategory

/-- The hom categories in a locally discrete bicategory are discrete groupoids. -/
instance CategoryTheory.LocallyDiscrete.instIsLocallyGroupoid (B : Type*) [Category* B] :
    IsLocallyGroupoid (LocallyDiscrete B) :=
  fun i j ↦ inferInstanceAs (IsGroupoid (Discrete (i.as ⟶ j.as)))
