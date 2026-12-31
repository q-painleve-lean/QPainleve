/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.PrincipalParts.Basic
import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree

/-! # Flat quotients along a scalar flag -/

public section

open CategoryTheory Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y T : Scheme.{u}} {π : Y ⟶ T}

/-- Flatness of the quotient by the upper endpoint propagates down a flag
because each successive quotient is a vector bundle. -/
theorem IsScalarFlag.isFlatOver_cokernel [Flat π] {M : Y.Modules} {n : ℕ}
    {b : M ⟶ M} {t : Fin n → Γ(Y, ⊤)} {d : Fin n → ℕ}
    {U V : Subobject M} {L : Fin (n + 1) → Subobject M}
    (h : IsScalarFlag b t d U V L) (hv : IsFlatOver (cokernel V.arrow) π)
    (r : Fin (n + 1)) : IsFlatOver (cokernel (L r).arrow) π := by
  refine isFlatOver_cokernel_of_fin_grades h.mono ?_ ?_ r
  · intro i
    exact isFlatOver_of_isFiniteLocallyFree π (isVectorBundleOfRank_iff.mp (h.rank i)).choose
  · rwa [h.last]

end AlgebraicGeometry.Scheme.Modules.Filtration
