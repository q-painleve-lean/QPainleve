/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Lattice

/-! # Punctured factors with cyclic flags -/

public section

open scoped PowerSeries LaurentSeries
open TauCeti

namespace QPainleve.ToricQConnection

universe u v

variable {R : Type u} [CommRing R]

/-- A punctured factor of slope `a / m` with its reference lattice and
an ordered flag of length `r`. The graded ranks and values may vary. -/
structure CyclicFactor (p : Rˣ) (m : ℕ) (a : ℤ) (r : ℕ) where
  /-- The module over the punctured formal disk. -/
  carrier : Type v
  [add : AddCommGroup carrier]
  [base : Module R carrier]
  [power : Module R⟦X⟧ carrier]
  [laurent : Module R⸨X⸩ carrier]
  [baseTower : IsScalarTower R R⟦X⟧ carrier]
  [powerTower : IsScalarTower R⟦X⟧ R⸨X⸩ carrier]
  /-- The local semilinear shift, viewed over the base ring. -/
  shift : carrier ≃ₗ[R] carrier
  /-- The reference lattice on the factor. -/
  lattice : ProjectiveLattice R⟦X⟧ R⸨X⸩ carrier
  /-- The boundary values in the local coordinate. -/
  value : Fin r → R
  /-- Ranks of the successive graded pieces. -/
  weight : Fin r → ℕ
  /-- Boundary values vanish on zero-rank stages. -/
  value_eq_zero : ∀ i, weight i = 0 → value i = 0
  /-- The ordered cyclic flag on the reference lattice. -/
  flag : CyclicEndFlag p shift m a value weight lattice

attribute [instance] CyclicFactor.add CyclicFactor.base CyclicFactor.power CyclicFactor.laurent
  CyclicFactor.baseTower CyclicFactor.powerTower

end QPainleve.ToricQConnection
