/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Exceptional

/-!
# The exceptional ideal on the affine-base blowup

The exceptional subscheme is cut out by the inverse image of the center ideal
under the structure morphism from the projective spectrum of the Rees algebra.
-/

open AlgebraicGeometry CategoryTheory reesAlgebra
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- The pullback of a center ideal to its blowup over an affine base. -/
public noncomputable abbrev Ideal.blowupExceptionalIdeal {R : Type u} [CommRing R] (I : Ideal R) :
    (Proj (grade I)).IdealSheafData :=
  (ofIdealTop (I.map (Scheme.ΓSpecIso (.of R)).inv.hom)).comap
    (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom)
