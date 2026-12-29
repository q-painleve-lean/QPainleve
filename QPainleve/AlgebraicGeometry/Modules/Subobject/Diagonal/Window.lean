/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Flat
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Window

/-! # Universal windows from epic diagonals -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type*}

/-- A surjective diagonal with flat principal parts makes its bundle
kernel a universal window, with the usual identity and composition comparisons. -/
theorem HasDiagonalRank.window [Finite I] {U : I → Subobject M} {r : ℕ}
    (h : HasDiagonalRank U r) (hf : ∀ i, IsFlatOver (cokernel (U i).arrow) (𝟙 Y)) :
    Filtration.Window (r : ℤ) U where
  fixedRank _ := by simpa using h.rank
  injective _ _ g := by
    have := h.epi
    exact mono_pullback_iInf_of_epi U hf g
  comparison _ _ g := by
    have := h.epi
    exact pulled_iInf_of_epi_quotientDiagonal U g
  vanish hn := by omega

end AlgebraicGeometry.Scheme.Modules
