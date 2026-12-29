/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.ResidualFactors
public import QPainleve.AlgebraicGeometry.IdealSheaf.Inclusion

/-! # Projectivity of residual factors -/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- A residual factor is projective whenever the corresponding total divisor is. -/
theorem isProjectiveOver_residualFactors (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] {m : ℕ} (E : Fin (m + 1) → X.IdealSheafData)
    (l : Fin (m + 1)) [(E l).subscheme.IsProjectiveOver R] :
    (residualFactors E l).subscheme.IsProjectiveOver R :=
  isProjectiveOver_subscheme_of_le R (le_residualFactors E l)

end AlgebraicGeometry.Scheme.IdealSheafData
