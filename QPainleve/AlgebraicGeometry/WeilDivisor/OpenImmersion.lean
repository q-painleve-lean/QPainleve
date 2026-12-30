/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import QPainleve.AlgebraicGeometry.WeilDivisor.Basic

/-! # Restriction to an open containing every codimension-one point -/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- Restriction along an open immersion is a bijection of Weil divisor groups
if the image contains all codimension-one points. -/
theorem WeilDivisor.pullback_bijective_of_forall_mem_range
    (hj : ∀ p : CodimensionOnePoint X, (p : X) ∈ Set.range j) :
    Function.Bijective (pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective j)) :=
  pullback_bijective (CodimensionOnePoint.mapOfIsOpenImmersion_bijective j hj)

end TauCeti.AlgebraicGeometry
