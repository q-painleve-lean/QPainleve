/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Rounded Laurent lattice bounds
-/

public section

open scoped LaurentSeries

namespace TauCeti.LaurentSeries

/-- Two rounded lower bounds give a product bound rounded after addition. -/
theorem mul_mem_lattice_ceil {Γ S : Type*} [Ring Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [FloorRing Γ] [Semiring S] {i j : Γ} {x y : S⸨X⸩}
    (hx : x ∈ lattice S S ⌈i⌉) (hy : y ∈ lattice S S ⌈j⌉) :
    x * y ∈ lattice S S ⌈i + j⌉ :=
  lattice_antitone (Int.ceil_add_le i j) (mul_mem_lattice hx hy)

end TauCeti.LaurentSeries
