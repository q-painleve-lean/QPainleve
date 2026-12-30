/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-! # The Picard group of a closed point -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

/-- The closed subscheme cut out by a closed point is the spectrum of its
residue field and has trivial Picard group. -/
theorem IsClosed.subsingleton_lineBundleClass_ker_fromSpecResidueField
    {X : Scheme.{u}} {p : X} (hp : IsClosed ({p} : Set X)) :
    Subsingleton (LineBundleClass (X.fromSpecResidueField p).ker.subscheme) := by
  have : IsClosedImmersion (X.fromSpecResidueField p) :=
    isClosed_singleton_iff_isClosedImmersion.mp hp
  let e := asIso (X.fromSpecResidueField p).toImage
  exact (LineBundleClass.pullbackEquiv e).injective.subsingleton
