/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

/-!
# Finite type of relative differentials

Over an affine base, the relative differentials of a scheme locally of finite type
form a finite type sheaf of modules.
-/

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- Relative differentials are of finite type when the structure morphism is locally
of finite type. -/
public instance isFiniteType_relativeDifferentials (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))] :
    (X.relativeDifferentials R).IsFiniteType :=
  (Scheme.Modules.isFiniteType_iff_finite_sections _).mpr fun U hU ↦
    finite_relativeDifferentials_sections R X ⟨U, hU⟩

end TauCeti.AlgebraicGeometry
