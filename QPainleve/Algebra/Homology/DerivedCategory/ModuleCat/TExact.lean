/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.CategoryTheory.Triangulated.TStructure.TExact
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # Right t-exactness of derived extension of scalars -/

public section

open CategoryTheory DerivedCategory TauCeti

universe u w w'

namespace TauCeti

instance {R S : Type u} [CommRing R] [CommRing S]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]
    (f : R →+* S) :
    (derivedExtendScalars f).RightTExact TStructure.t TStructure.t :=
  ((derivedExtendScalarsAdj f).rightTExact_iff_leftTExact TStructure.t TStructure.t).mpr
    inferInstance

end TauCeti
