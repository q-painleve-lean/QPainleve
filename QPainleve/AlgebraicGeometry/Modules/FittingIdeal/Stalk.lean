/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-! # Fitting ideals on stalks -/

public section

universe u

open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]

/-- Fitting ideals commute with passage to the stalk. -/
@[simp]
theorem stalkIdeal_fittingIdeal (x : X) (k : ℕ) :
    (M.fittingIdeal (fun U ↦ M.finite_sections_of_isAffineOpen _ U.property) k).stalkIdeal x =
      TauCeti.fittingIdeal (X.presheaf.stalk x) (M.presheaf.stalk x) k := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  rw [IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ x hxU, fittingIdeal_ideal]
  let y : U := ⟨x, hxU⟩
  let := X.presheaf.algebra_section_stalk y
  let := M.moduleSectionStalk y
  let := M.isScalarTower_sectionStalk y
  have := M.finite_sections_of_isAffineOpen U hU
  exact ((M.isBaseChange_germₗ y hU).fittingIdeal_eq_map k).symm

end AlgebraicGeometry.Scheme.Modules
