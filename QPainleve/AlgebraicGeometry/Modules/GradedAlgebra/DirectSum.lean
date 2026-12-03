/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.DirectSum

/-!
# Detecting graded algebra isomorphisms on direct sums

An isomorphism of direct-sum algebras induced by a graded map detects an
isomorphism in each homogeneous degree and hence an isomorphism of graded
algebras.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry

universe u

namespace GradedQuasicoherentAlgebra

variable {X : Scheme.{u}}

/-- A map of graded quasicoherent algebras is invertible if the underlying map of
direct-sum algebras is invertible. -/
instance : (toQuasicoherentAlgebra (X := X)).ReflectsIsomorphisms where
  reflects g _ := isIso_of_isIso_toQuasicoherentAlgebra_map g

end GradedQuasicoherentAlgebra

end TauCeti.AlgebraicGeometry
