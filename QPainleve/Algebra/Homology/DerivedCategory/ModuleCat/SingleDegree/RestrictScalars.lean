/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Single.Degree
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Equivalence
public import TauCeti.Algebra.Category.ModuleCat.Invertible

/-! # Single-degree objects under restriction of scalars -/

public section

open CategoryTheory TauCeti ModuleCat

universe u v w w'

namespace DerivedCategory

variable (R : Type u) [CommRing R] {A : Type v} [Ring A] [Algebra R A]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
    (K : DerivedCategory (ModuleCat.{u} A)) (j : ℤ)

local notation "F" => ModuleCat.restrictScalars (algebraMap R A)

/-- A derived module is a line over the base in one degree precisely
when it is represented in that degree by an ordinary module which is
invertible after restriction of scalars. -/
theorem singleDegreeProperty_one_restrictScalars_iff :
    singleDegreeProperty R j 1 ((F).mapDerivedCategory.obj K) ↔
      ∃ M : ModuleCat.{u} A, Module.Invertible R ((F).obj M) ∧
        Nonempty (K ≅ (singleFunctor _ j).obj M) := by
  rw [singleDegreeProperty_one_iff]
  simpa only [invertibleModules_iff] using
    (F).exists_iso_singleFunctor_mapDerivedCategory_obj_iff (invertibleModules R) K j

end DerivedCategory
