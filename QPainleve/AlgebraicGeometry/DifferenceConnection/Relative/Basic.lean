/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Basic

/-! # Basic transport lemmas for relative difference connections -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

universe u

variable {X : Scheme.{u}} {σ : X ⟶ X} {I : X.IdealSheafData}

/-- Transport a connection and then forget to modules. -/
theorem eqToHom_hom_hom_hom {A B : RelativeDifferenceConnection σ I} (w : A = B) :
    (eqToHom w).hom.hom.hom = eqToHom (congrArg (fun L ↦ (sheaf L).obj) w) :=
  eqToHom_map (forget σ I ⋙ (isFiniteLocallyFree X).ι) w

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
