/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ClosedPoint

/-!
# Strict transforms of regular curves

The strict transform of a regular integral curve in a point blowup maps
isomorphically onto the curve. The center restricts either to the unit ideal
or to the ideal of a reduced closed point of the curve.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The blowup projection induces an isomorphism from the strict transform of
a regular irreducible curve to that curve. -/
theorem exists_iso_strictTransform_of_regularCurve
    {X : Scheme.{u}} (C : X.IdealSheafData)
    [IrreducibleSpace C.subscheme] [TauCeti.AlgebraicGeometry.IsRegular C.subscheme]
    (hdim : topologicalKrullDim C.subscheme = 1)
    {p : X} (hp : IsClosed ({p} : Set X)) :
    let I := (X.fromSpecResidueField p).ker
    let C' := (I.blowupMap C.subschemeι).ker
    ∃ e : C'.subscheme ≅ C.subscheme, e.hom ≫ C.subschemeι = C'.subschemeι ≫ I.blowupToBase :=
  have h := C.subschemeι.isEffectiveCartier_comap_ker_fromSpecResidueField hdim hp
  ⟨blowupStrictTransformIso _ _ h, blowupStrictTransformIso_hom_comp _ _ h⟩

end AlgebraicGeometry.Scheme.IdealSheafData
