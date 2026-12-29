/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.AffineSupport
public import QPainleve.AlgebraicGeometry.Modules.Flat.FinitePresentation

/-! # Local freeness of direct images on affine support -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))

include hM in
/-- On affine support the direct image is a vector bundle precisely
when it is finitely presented and the family is flat over the base. -/
theorem isFiniteLocallyFree_pushforward_iff
    [IsAffineHom ((M.annihilator hM).subschemeι ≫ f)] :
    isFiniteLocallyFree S ((pushforward f).obj M) ↔
      ((pushforward f).obj M).IsFinitePresentation ∧ M.IsFlatOver f := by
  rw [isFiniteLocallyFree_iff_isFinitePresentation_and_isFlatOver,
    isFlatOver_pushforward_iff_of_affine_support f M hM, Category.comp_id]

end AlgebraicGeometry.Scheme.Modules
