/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
import TauCeti.Algebra.Algebra.Tower

/-! # Restriction of scalars on bundled modules -/

public section

namespace ModuleCat.Algebra

/-- The base action on a bundled module agrees with any compatible base action. -/
theorem instModuleCarrier_of {R : Type*} [Ring R] (k : Type*) [CommSemiring k] [Algebra k R]
    (N : Type*) [AddCommGroup N] [Module R N] [mN : Module k N] [hN : IsScalarTower k R N] :
    instModuleCarrier (M := of R N) = mN :=
  Module.ext_of_isScalarTower (S := R) _ _
    (instIsScalarTowerCarrier (M := of R N)) hN

end ModuleCat.Algebra
