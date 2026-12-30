/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint

/-! # Restriction to an open containing every codimension-one point -/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- Restriction recovers every coefficient as long as no prime divisor is missed. -/
theorem CodimensionOnePoint.mapOfIsOpenImmersion_bijective
    (hj : ∀ p : CodimensionOnePoint X, (p : X) ∈ Set.range j) :
    Function.Bijective (mapOfIsOpenImmersion j) :=
  ⟨mapOfIsOpenImmersion_injective j, fun p ↦ (mem_range_mapOfIsOpenImmersion j).mpr (hj p)⟩

end TauCeti.AlgebraicGeometry
