/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Smoothness at a regular point over a perfect field

The affine criterion for the smooth locus identifies smoothness at a point with formal
smoothness of its local algebra. Over a perfect field this follows from regularity.
-/

public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

/-- A point of the smooth locus above a regular base has regular local ring. -/
theorem isRegularLocalRing_stalk_of_mem_smoothLocus {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [IsLocallyNoetherian Y]
    [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)] {x : X} (hx : x ∈ f.smoothLocus) :
    IsRegularLocalRing (X.presheaf.stalk x) :=
  (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion
    f.smoothLocus.ι ⟨x, hx⟩).mpr
    (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (f.smoothLocus.ι ≫ f) ⟨x, hx⟩)

end AlgebraicGeometry.Scheme.Hom
