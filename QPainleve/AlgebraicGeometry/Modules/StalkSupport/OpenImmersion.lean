/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Flat

/-! # Generic support under open immersions -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

/-- Passing to a nonempty open preserves and reflects generic vanishing. -/
theorem genericPoint_mem_stalkSupport_pullback_iff {X Y : Scheme.{u}}
    [IrreducibleSpace X] [IrreducibleSpace Y]
    (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) :
    genericPoint Y ∈ ((pullback j).obj M).stalkSupport ↔ genericPoint X ∈ M.stalkSupport := by
  rw [stalkSupport_pullback_of_flat, Set.mem_preimage, genericPoint_eq_of_isOpenImmersion]

end AlgebraicGeometry.Scheme.Modules
