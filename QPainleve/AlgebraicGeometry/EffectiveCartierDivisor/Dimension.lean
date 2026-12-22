/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Local dimension along an effective Cartier divisor

The local ring of an effective Cartier divisor has dimension one less than the ambient local
ring. In particular, the generic points of its support have codimension one in the ambient
scheme. The comparison uses the closed-immersion stalk map and the nonzerodivisor equation of
the divisor. The dimension formula for the quotient is
[The Stacks Project, Lemma 10.60.13](https://stacks.math.columbia.edu/tag/00KW).
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} [IsLocallyNoetherian X] {I : X.IdealSheafData}

open Order in
/-- The points of an effective Cartier divisor with ambient codimension one
are exactly its component generic points. -/
@[simp]
theorem IsEffectiveCartier.coheight_subschemeι_eq_one_iff
    (hI : I.IsEffectiveCartier) (x : I.subscheme) :
    coheight (I.subschemeι x) = 1 ↔ coheight x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hI.coheight_subschemeι_of_isMax (coheight_eq_zero.mp hx)⟩
  have h := hI.ringKrullDim_stalk_subscheme_add_one x
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, hx, WithBot.coe_one] at h
  apply WithBot.coe_injective
  rw [WithBot.coe_zero]
  exact ENat.WithBot.add_one_cancel.mp (by simpa only [zero_add] using h)

end AlgebraicGeometry.Scheme.IdealSheafData
