/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProjectivePlane
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Picard
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
import QPainleve.AlgebraicGeometry.Cohomology.ProjectiveSpace.EulerCharacteristic

/-!
# The intersection form of the projective plane

The Euler characteristic of a line bundle on the projective plane is the quadratic
polynomial in its Picard coordinate given by the cohomology of the twists. Its mixed
difference identifies the native surface intersection pairing with integer multiplication.
In particular, the hyperplane generator has square one. The calculation combines
`QPainleve.eulerCharBelow_twistingSheaf_projectivePlane` with Tau Ceti's
`Chow.classIntersectionNumber_eq`.
-/

public section

open AlgebraicGeometry
open TauCeti.SymmetricAlgebra

universe u

namespace TauCeti.AlgebraicGeometry

variable (k : Type u) [Field k]

local notation "P" => Proj (homogeneousSubmodule k (Fin 3 → k))
local notation "degree" => Module.Basis.picardTwistEquiv (Pi.basisFun k (Fin 3))

/-- Twice the Euler characteristic of a projective-plane class is `(d+1)(d+2)`, where
`d` is its coordinate in the Picard group. -/
theorem LineBundleClass.two_mul_eulerCharBelow_projectivePlane (a : LineBundleClass P) :
    2 * eulerCharBelow k a 3 =
      (degree (Additive.ofMul a) + 1) * (degree (Additive.ofMul a) + 2) := by
  let d := degree (Additive.ofMul a)
  have ha : mk (Proj.symmetricAlgebraTwistingBundle k (Fin 3 → k) d) = a :=
    mk_twistingSheaf_picardTwistEquiv (by simp) a
  rw [← ha, eulerCharBelow_mk, Proj.symmetricAlgebraTwistingBundle_obj]
  refine ((Pi.basisFun k (Fin 3)).two_mul_eulerCharBelow_twistingSheaf_of_card_eq_three
    (Fintype.card_fin 3) d).trans ?_
  rw [ha]

end TauCeti.AlgebraicGeometry
