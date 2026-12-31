/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

/-! # A product of semilinear maps with common scalar morphism -/

public section

namespace LinearMap

variable {ι R S : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
    {M N : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module S (N i)]

/-- The semilinear version of `LinearMap.piMap`. -/
def piMapₛₗ (f : ∀ i, M i →ₛₗ[σ] N i) : (∀ i, M i) →ₛₗ[σ] (∀ i, N i) where
  toFun x i := f i (x i)
  map_add' x y := funext fun i ↦ map_add (f i) (x i) (y i)
  map_smul' c x := funext fun i ↦ map_smulₛₗ (f i) c (x i)

/-- The underlying function applies the given maps coordinatewise. -/
@[simp] theorem coe_piMapₛₗ (f : ∀ i, M i →ₛₗ[σ] N i) :
    ⇑(piMapₛₗ f) = Pi.map fun i ↦ ⇑(f i) := by
  rw [piMapₛₗ]
  rfl

end LinearMap
