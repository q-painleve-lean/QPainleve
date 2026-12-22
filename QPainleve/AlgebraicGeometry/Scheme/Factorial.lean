/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic

import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization

/-!
# Factorial stalks of affine schemes

A stalk of the spectrum of a factorial ring is factorial, since it is the localization
of the coordinate ring at the corresponding prime.
-/

public section

namespace AlgebraicGeometry

/-- A point in an open affine chart with factorial coordinate ring has a factorial stalk. -/
theorem Scheme.Hom.uniqueFactorizationMonoid_stalk_of_affineChart {X : Scheme} {R : CommRingCat}
    (j : Spec R ⟶ X) [IsOpenImmersion j] [UniqueFactorizationMonoid R] (x : Spec R) :
    UniqueFactorizationMonoid (X.presheaf.stalk (j x)) :=
  (CategoryTheory.asIso (j.stalkMap x)).commRingCatIsoToRingEquiv.toMulEquiv.symm
    |>.uniqueFactorizationMonoid
      (TauCeti.AlgebraicGeometry.StructureSheaf.uniqueFactorizationMonoid_stalk x)

end AlgebraicGeometry
