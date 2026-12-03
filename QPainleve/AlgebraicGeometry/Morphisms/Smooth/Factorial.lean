/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Local factoriality of smooth surfaces

Smoothness over a field makes the local rings regular, so they are unique factorization domains.
-/

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Every stalk of a scheme smooth of relative dimension two over a field is factorial. -/
public theorem uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 2 f] (x : X) :
    UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have : IsRegular X := IsRegular.of_smooth f
  infer_instance

end AlgebraicGeometry.Scheme.Hom
