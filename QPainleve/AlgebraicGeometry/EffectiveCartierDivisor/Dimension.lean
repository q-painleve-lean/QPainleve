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
import Mathlib.RingTheory.KrullDimension.Regular
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.Sober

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

/-- At a point of an effective Cartier divisor, the dimension of its local ring plus one is
the dimension of the ambient local ring. -/
theorem IsEffectiveCartier.ringKrullDim_stalk_add_one (hI : I.IsEffectiveCartier)
    (x : I.subscheme) :
    ringKrullDim (I.subscheme.presheaf.stalk x) + 1 =
      ringKrullDim (X.presheaf.stalk (I.subschemeι x)) := by
  obtain ⟨_, ha, hamem, -, ⟨e⟩⟩ := hI.exists_stalkIdeal_eq_span_and_quotient x
  rw [← ringKrullDim_eq_of_ringEquiv e]
  exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim ha hamem

open Order in
/-- A generic point of an effective Cartier divisor has codimension one in the ambient scheme. -/
theorem IsEffectiveCartier.coheight_subschemeι_of_coheight_eq_zero
    (hI : I.IsEffectiveCartier) {x : I.subscheme} (hx : coheight x = 0) :
    coheight (I.subschemeι x) = 1 := by
  have hdim := hI.ringKrullDim_stalk_add_one x
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, hx, WithBot.coe_zero,
    zero_add, ← WithBot.coe_one, WithBot.coe_inj] at hdim
  exact hdim.symm

open Order in
/-- The points of an effective Cartier divisor with ambient codimension one
are exactly its component generic points. -/
@[simp]
theorem IsEffectiveCartier.coheight_subschemeι_eq_one_iff
    (hI : I.IsEffectiveCartier) (x : I.subscheme) :
    coheight (I.subschemeι x) = 1 ↔ coheight x = 0 := by
  refine ⟨fun hx ↦ ?_, hI.coheight_subschemeι_of_coheight_eq_zero⟩
  have h := hI.ringKrullDim_stalk_add_one x
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, hx, WithBot.coe_one] at h
  apply WithBot.coe_injective
  rw [WithBot.coe_zero]
  exact ENat.WithBot.add_one_cancel.mp (by simpa only [zero_add] using h)

end AlgebraicGeometry.Scheme.IdealSheafData
