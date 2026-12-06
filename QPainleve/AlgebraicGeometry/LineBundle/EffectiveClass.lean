/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.LineBundleClass
public import TauCeti.AlgebraicGeometry.CartierDivisor.Excision

/-!
# Effective Picard classes

Effective Cartier divisors determine an additive submonoid of the Picard group.
On a Noetherian locally factorial scheme this is also the image of nonnegative Weil divisors.
-/

public noncomputable section

open AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

universe u

local notation "Pic(" Z ")" => Additive (LineBundleClass Z)

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsIntegral X]

/-- If the difference of two classes is effective, ineffectivity of a twist of the first
class implies ineffectivity of the same twist of the second. -/
theorem notMem_effectiveClasses_add_of_sub_mem {a b c : Pic(X)}
    (ha : c + a ∉ X.effectiveClasses) (hab : a - b ∈ X.effectiveClasses) :
    c + b ∉ X.effectiveClasses := fun h ↦ ha (by
  have hsum := X.effectiveClasses.add_mem hab h
  rwa [show a - b + (c + b) = c + a by abel] at hsum)

end AlgebraicGeometry.Scheme
