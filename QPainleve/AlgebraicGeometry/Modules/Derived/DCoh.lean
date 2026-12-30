/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DCoh
public import QPainleve.Algebra.Homology.DerivedCategory.Resolution.Orthogonal

/-! # Double orthogonality for bounded coherent complexes -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- Bounded coherent complexes are in the double orthogonal of a shift-stable
class as soon as its sheaves admit successive epimorphisms onto coherent sheaves. -/
theorem DCohBounded_le_leftOrthogonal_rightOrthogonal_of_epi
    (P : ObjectProperty (DerivedCategory X.Modules)) [P.IsStableUnderShift ℤ]
    (h : ∀ M : X.Modules, M.IsFinitePresentation → ∃ (B : X.Modules) (p : B ⟶ M),
      (kernel p).IsFinitePresentation ∧ Epi p ∧ P ((singleFunctor X.Modules 0).obj B)) :
    DCohBounded X ≤ P.rightOrthogonal.leftOrthogonal := by
  intro K hK
  obtain ⟨hc, hb⟩ := DCohBounded.mem_iff.mp hK
  exact leftOrthogonal_rightOrthogonal_of_bounded_of_epi (isFinitePresentation X) P h hb
    (DCoh.mem_iff.mp hc)

end AlgebraicGeometry.Scheme.Modules
