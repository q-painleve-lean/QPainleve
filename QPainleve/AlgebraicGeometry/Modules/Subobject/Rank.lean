/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import QPainleve.AlgebraicGeometry.Modules.Subobject.Subquotient

/-! # Bundle ranks of pulled subquotients -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {U V : Subobject M} {r : ℕ}

/-- The quotient of two pulled subobjects has the original bundle rank
provided the larger inclusion stays monic. -/
theorem isVectorBundleOfRank_pulledCokernel (g : T ⟶ Y) (h : U ≤ V)
    (hm : Mono ((pullback g).map V.arrow))
    (hr : isVectorBundleOfRank Y r (cokernel (ofLE U V h))) :
    isVectorBundleOfRank T r (cokernel (ofLE _ _ (pulled_mono g h))) :=
  (isVectorBundleOfRank T r).prop_of_iso (pulledCokernelIso g h hm)
    (isVectorBundleOfRank_pullback g hr)

end AlgebraicGeometry.Scheme.Modules
