/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.LineBundle
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Class

/-! # Torsion cycles are unchanged by twisting by a line bundle -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) (L : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]

variable [IrreducibleSpace X] [IsNoetherian X] [M.IsQuasicoherent] [M.IsFiniteType]
    (hM : genericPoint X ∉ M.stalkSupport)

@[simp] theorem torsionDivisor_tensor_of_isInvertible :
    (L ⊗ M).torsionDivisor (by simpa using hM) = M.torsionDivisor hM := by
  apply WeilDivisor.ext
  intro p
  rw [coeff_torsionDivisor, coeff_torsionDivisor, length_stalk_tensor_of_isInvertible]

end AlgebraicGeometry.Scheme.Modules
