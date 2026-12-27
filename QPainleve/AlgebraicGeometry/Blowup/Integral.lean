/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import Mathlib.AlgebraicGeometry.Properties
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Integrality of blowups

The blowup of a closed point on a smooth integral surface over a field is integral.
-/

public section

open CategoryTheory Order TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} {p : X}

local notation "Iₚ" =>
  vanishingIdeal (Closeds.mk (closure (Set.singleton p)) isClosed_closure)

/-- The blowup of a closed point on an integral smooth surface over a field
is integral. -/
theorem isIntegral_blowup_closed_point {k : Type*} [Field k] [IsIntegral X]
    (g : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 g]
    (hp : IsClosed ({p} : Set X)) : IsIntegral (Iₚ).blowup := by
  have : Smooth g := SmoothOfRelativeDimension.smooth 2 g
  have := isRegularLocalRing_stalk_of_smooth g p
  exact (BlowupTower.IsRegularPointTower.nil.snoc p hp inferInstance
    (((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq g 2).mp inferInstance).2 p hp))
      |>.isIntegral

end AlgebraicGeometry.Scheme.IdealSheafData
