/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Basic
public import QPainleve.AlgebraicGeometry.Modules.Flat.Extensions
import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree

/-! # Flat quotients along finite flags -/

public section

open CategoryTheory Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y T : Scheme.{u}} {π : Y ⟶ T}

/-- Flatness of the last quotient propagates down a finite chain with flat grades. -/
theorem isFlatOver_cokernel_of_fin_grades {M : Y.Modules} {n : ℕ}
    {L : Fin (n + 1) → Subobject M} (hm : Monotone L)
    (hg : ∀ i : Fin n, IsFlatOver (cokernel (ofLE _ _ (hm i.castSucc_le_succ))) π)
    (hv : IsFlatOver (cokernel (L (Fin.last n)).arrow) π)
    (r : Fin (n + 1)) : IsFlatOver (cokernel (L r).arrow) π := by
  induction r using Fin.reverseInduction with
  | last => exact hv
  | cast r ih =>
    rw [← ofLE_arrow (hm r.castSucc_le_succ)]
    exact (flatOver π).prop_X₂_of_shortExact
      (TauCeti.cokernelCompSequence_shortExact _ _)
      (hg r) ih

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
