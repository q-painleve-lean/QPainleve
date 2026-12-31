/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Point.Basic
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf

import QPainleve.AlgebraicGeometry.Blowup.Smooth
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField

/-!
# Blowups of distinguished sections on toric surfaces

Blowing up the distinguished closed point of a cone on a regular rank-two toric surface produces
an integral exceptional divisor.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k]

/-- The exceptional subscheme over a distinguished point of a regular toric surface is integral. -/
theorem isIntegral_exceptional_distinguishedSection {N : Type u} {V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    (Φ : Fan i) (hΦ : Φ.IsRegular) (σ : Φ.cones) (hN : Module.finrank ℤ N = 2) :
    let I := (Φ.distinguishedSection (R := k) σ).ker
    IsIntegral (I.comap I.blowupToBase).subscheme := by
  dsimp only
  have : SmoothOfRelativeDimension 2 (Φ.finiteFanSchemeToSpec k) :=
    hN ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k
  rw [(Φ.distinguishedSection (R := k) σ).ker_eq_ker_fromSpecResidueField]
  exact (Φ.finiteFanSchemeToSpec k).isIntegral_exceptional_blowup_of_closedPoint
    (Φ.isClosed_singleton_distinguishedSection k σ)

end TauCeti.Toric.Fan
