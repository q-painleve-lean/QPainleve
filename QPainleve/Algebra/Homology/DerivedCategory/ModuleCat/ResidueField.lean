/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-! # Derived maps from the residue field of a local ring -/

public section

open CategoryTheory IsLocalRing ModuleCat DerivedCategory
open scoped ModuleCat.Algebra

universe u w

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)]

local notation "κ" => ResidueField R
local notation "F" => singleFunctor (ModuleCat R) (0 : ℤ)
local notation "P" => (Functor.obj F (of R κ))

/-- The maximal ideal kills every map out of the residue field in degree zero. -/
theorem _root_.DerivedCategory.maximalIdeal_smul_hom_from_residueField_eq_zero
    (X : DerivedCategory (ModuleCat.{u} R))
    (r : R) (hr : r ∈ maximalIdeal R) (f : P ⟶ X) : r • f = 0 := by
  have he : r • 𝟙 (of R κ) = 0 := by
    ext x
    exact ResidueField.smul_eq_zero_of_mem_maximalIdeal hr (x : κ)
  have hid : r • 𝟙 P = 0 := by
    simpa using congrArg (singleFunctor (ModuleCat R) 0).map he
  rw [← Category.id_comp f, ← Linear.smul_comp, hid, Limits.zero_comp]

end IsLocalRing
