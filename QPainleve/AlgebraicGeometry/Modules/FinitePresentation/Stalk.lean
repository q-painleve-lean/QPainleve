/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-! # Finite presentation at a stalk -/

public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Stalks of a finitely presented sheaf are finitely presented over the local rings. -/
theorem finitePresentation_stalk {X : Scheme.{u}} (M : X.Modules) [M.IsFinitePresentation]
    (x : X) : Module.FinitePresentation (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have := M.finitePresentation_sections_of_isAffineOpen U hU
  let y : U := ⟨x, hxU⟩
  let := X.presheaf.algebra_section_stalk y
  let := M.moduleSectionStalk y
  let := M.isScalarTower_sectionStalk y
  exact Module.FinitePresentation.of_equiv (M.isBaseChange_germₗ y hU).equiv

end AlgebraicGeometry.Scheme.Modules
