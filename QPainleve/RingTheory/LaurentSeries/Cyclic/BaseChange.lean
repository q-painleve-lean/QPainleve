/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock

/-! # Scalar extension of a cyclic monomial matrix -/

public section

open scoped LaurentSeries
open HahnSeries Matrix

namespace TauCeti.LaurentSeries

variable {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)

local notation "φ" => (HahnSeries.mapRingHom f : R⸨X⸩ →+* S⸨X⸩)
local notation "ψ" => Units.map f.toMonoidHom

/-- Scalar extension acts entrywise on the units of a cyclic block. -/
@[simp] theorem mapRingHom_cyclicMonomialMatrix {m : ℕ} [NeZero m] (a : ℤ)
    (u : ZMod m → Rˣ) :
    (cyclicMonomialMatrix a u).map φ = cyclicMonomialMatrix a (fun i ↦ ψ (u i)) := by
  apply Matrix.ext
  intro i j
  rw [map_apply, cyclicMonomialMatrix_apply, cyclicMonomialMatrix_apply]
  split
  · rw [mapRingHom_apply]
    exact HahnSeries.map_single f.toZeroHom
  · exact map_zero _

end TauCeti.LaurentSeries
