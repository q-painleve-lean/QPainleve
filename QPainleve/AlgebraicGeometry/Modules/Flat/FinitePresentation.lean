/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Flat.Basic
public import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-! # Flatness and finite presentation of finite locally free sheaves -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules)

/-- Finite presentation and flatness over the identity characterize
finite locally free sheaves on any scheme. -/
theorem isFiniteLocallyFree_iff_isFinitePresentation_and_isFlatOver :
    isFiniteLocallyFree X M ↔ M.IsFinitePresentation ∧ M.IsFlatOver (𝟙 X) := by
  constructor
  · intro h
    exact ⟨h.2,
      isFlatOver_of_isFiniteLocallyFree (𝟙 X) h⟩
  rintro ⟨hp, hf⟩
  refine M.isFiniteLocallyFree_iff_forall_isAffineOpen.mpr fun U hU ↦ ?_
  have := M.finitePresentation_sections_of_isAffineOpen U hU
  have := hf.flat_sections_id hU
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

end AlgebraicGeometry.Scheme.Modules
