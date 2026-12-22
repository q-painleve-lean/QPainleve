/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Cartier reduced total transforms on smooth surfaces

After blowing up a closed point on a reduced effective Cartier divisor,
the reduced total transform is effective Cartier. Its ideal is the product
of the strict-transform ideal and the reduced exceptional ideal.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {k : Type u} [Field k] {X : Scheme.{u}}
  {D : X.IdealSheafData} {p : X}

local notation "I" => vanishingIdeal (Closeds.closure (singleton p))

/-- At a closed point on a reduced Cartier divisor, its reduced total transform
is Cartier. It consists of the strict transform and the reduced exceptional divisor. -/
theorem IsEffectiveCartier.radical_comap_blowupToBase_of_closedPoint
    (hD : D.IsEffectiveCartier)
    (s : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 s] [IsReduced D.subscheme]
    (hp : IsClosed ({p} : Set X)) (hpD : p ∈ D.support) :
    (D.comap (I).blowupToBase).radical.IsEffectiveCartier := by
  have : Smooth s := SmoothOfRelativeDimension.smooth 2 _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  have := isRegularLocalRing_stalk_of_smooth s p
  exact hD.isEffectiveCartier_radical_comap_blowupToBase_of_isClosed hp
    (((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq s 2).mp inferInstance).2 p hp) hpD

end AlgebraicGeometry.Scheme.IdealSheafData
