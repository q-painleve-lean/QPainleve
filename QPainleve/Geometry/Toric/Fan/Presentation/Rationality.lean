/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Presentation.Basic
public import QPainleve.Geometry.Toric.Fan.Rationality

import QPainleve.AlgebraicGeometry.Blowup.Tower.Modification

/-!
# Rationality from a toric presentation

The ordered internal and nodal blowups give a common resolution with the toric surface.
-/

public section

open CategoryTheory TauCeti.Toric

namespace AlgebraicGeometry.Scheme.IdealSheafData.ToricPresentation

universe u

/-- An integral smooth surface admitting a toric presentation is rational. -/
theorem isRationalOver {K : Type u} [Field K] {N : Type u} {V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {b : Module.Basis (Fin 2) ℤ N} {r : ℕ}
    {X : Scheme.{u}} [IsIntegral X] {D : X.IdealSheafData}
    {s : X ⟶ Spec (.of K)} [SmoothOfRelativeDimension 2 s]
    (P : D.ToricPresentation s b i r) : Scheme.IsRationalOver s := by
  let := P.complete.nonempty_cones
  let : Scheme.IsRationalOver (P.fan.finiteFanSchemeToSpec K) :=
    P.fan.finiteFanScheme_over K ▸
      (inferInstance : Scheme.IsRationalOver (P.fan.finiteFanScheme K ↘ Spec (.of K)))
  have hdim : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let : SmoothOfRelativeDimension 2 (P.fan.finiteFanSchemeToSpec K) :=
    hdim ▸ P.regular.smoothOfRelativeDimension_finiteFanSchemeToSpec K
  have h := Fan.isClosedPointTower_internalBlowupTower K b P.rays P.parameters
  exact h.isRationalOver_of_common_resolution P.isNodal.isClosedPointTower
      (s := P.fan.finiteFanSchemeToSpec K) P.iso.symm P.iso_over

end AlgebraicGeometry.Scheme.IdealSheafData.ToricPresentation
