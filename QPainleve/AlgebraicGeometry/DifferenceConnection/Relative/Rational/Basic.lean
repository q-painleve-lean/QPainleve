/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Rational

/-! # Additivity of rationalization of relative difference connections -/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

/-- Rationalization is additive since it preserves the underlying bundle maps. -/
instance {X : Scheme.{u}} [IsIntegral X] (σ : X ≅ X)
    (I : X.IdealSheafData) [Nonempty I.support.compl] : (toRational σ I).Additive := by
  have : (toRational σ I ⋙ RationalDifferenceConnection.forgetBundle σ).Additive :=
    inferInstanceAs (forget σ.hom I).Additive
  exact Functor.additive_of_comp_faithful _ (RationalDifferenceConnection.forgetBundle σ)

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
