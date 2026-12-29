/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Data.Int.Interval

/-! # Vanishing outside cohomological bounds -/

public section

open CategoryTheory Limits

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Cohomology vanishes outside any closed interval bounding the complex. -/
theorem isZero_homologyFunctor_obj_of_notMem_Icc (K : DerivedCategory C) (a b : ℤ)
    [K.IsGE a] [K.IsLE b] {i : ℤ} (hi : i ∉ Finset.Icc a b) :
    IsZero ((homologyFunctor C i).obj K) := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
  exact hi.elim (fun h ↦ isZero_of_isGE K a i h) (fun h ↦ isZero_of_isLE K b i h)

end DerivedCategory
