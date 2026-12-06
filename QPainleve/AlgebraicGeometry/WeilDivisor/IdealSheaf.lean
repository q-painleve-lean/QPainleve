/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.IdealSheaf
public import QPainleve.AlgebraicGeometry.CartierDivisor.Support

/-!
# Ideal sheaves of effective Weil divisors

On a locally factorial Noetherian integral scheme, an effective Weil divisor defines
the ideal sheaf of its effective Cartier representative.
-/

public section

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.SchemeWeilDivisor

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

attribute [local instance] IsNormalScheme.of_uniqueFactorizationMonoid_stalk

end

end TauCeti.AlgebraicGeometry.SchemeWeilDivisor
