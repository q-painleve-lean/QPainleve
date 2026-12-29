/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.CategoryTheory.Triangulated.TStructure.Bounded
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-! # Boundedness of perfect complexes of modules -/

public section

open CategoryTheory TauCeti.DerivedDeRham

universe u w

/-- A perfect complex is bounded for the standard t-structure. -/
theorem TauCeti.DerivedDeRham.IsPerfect.bounded {R : Type*} [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] {X : DerivedCategory (ModuleCat.{u} R)}
    (hX : IsPerfect R X) : DerivedCategory.TStructure.t.bounded X := by
  obtain ⟨K, a, b, ha, hb, -, -, ⟨e⟩⟩ := (DerivedCategory.isPerfect_iff X).mp hX
  exact ⟨⟨a, K, e.symm, ha⟩, ⟨b, K, e.symm, hb⟩⟩
