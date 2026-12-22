/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic

/-!
# Euler characteristics of restriction to an effective Cartier divisor

The exact sequence of an effective Cartier divisor gives the Euler characteristic of
a line bundle restricted to the divisor as a difference on the ambient projective scheme.
This uses the exact sequence and projection formula for the actual closed subscheme,
including its scheme structure. It uses Tau Ceti's `shortExact_tensor_toPushforwardSubscheme`
and `eulerCharBelow_tensor_pushforwardSubscheme`. For an integral curve with only constant
global functions, the difference of Euler characteristics gives its arithmetic genus minus one.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

variable {k : Type u} [Field k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsProjectiveOver k] {I : X.IdealSheafData}

open LineBundleClass in
/-- The Euler characteristic of the ideal line bundle of an integral effective Cartier curve
differs from that of the ambient projective scheme by its arithmetic genus minus one,
provided the curve has only constant global functions. -/
public theorem eulerCharBelow_sub_eulerCharBelow_one_eq_genus_sub_one
    [I.subscheme.IsCurveOver k] (hI : I.IsEffectiveCartier)
    (hX : topologicalKrullDim X < 3)
    (hconst : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k I.subscheme)) :
    eulerCharBelow k (LineBundleClass.mk hI.toInvertibleSheaf) 3 -
        eulerCharBelow k (1 : LineBundleClass X) 3 = (I.subscheme.genus k : ℤ) - 1 := by
  have h := hI.eulerCharBelow_one_subscheme k (n := 1) (by
    exact ENat.WithBot.lt_add_one_iff.mp (by exact_mod_cast hX))
  change _ = LineBundleClass.eulerCharBelow k _ 3 - LineBundleClass.eulerCharBelow k _ 3 at h
  rw [← LineBundleClass.mk_trivial, LineBundleClass.eulerCharBelow_mk,
    eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k hconst] at h
  omega

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
