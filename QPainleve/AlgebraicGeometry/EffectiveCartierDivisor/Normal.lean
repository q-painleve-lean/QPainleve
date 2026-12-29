/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence

/-! # The normal line of an effective Cartier divisor on the ambient scheme -/

public noncomputable section

open CategoryTheory.MonoidalCategory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {Y : Scheme} {I : Y.IdealSheafData}

/-- The normal line of an effective Cartier divisor, pushed to the ambient
scheme and written as the restriction of `𝒪(I)`. -/
def IsEffectiveCartier.normalPushforward (h : I.IsEffectiveCartier) : Y.Modules :=
  h.toInvertibleSheaf.dual.obj ⊗ I.pushforwardSubscheme

theorem IsEffectiveCartier.normalPushforward_def (h : I.IsEffectiveCartier) :
    h.normalPushforward = h.toInvertibleSheaf.dual.obj ⊗ I.pushforwardSubscheme := (rfl)

end AlgebraicGeometry.Scheme.IdealSheafData
