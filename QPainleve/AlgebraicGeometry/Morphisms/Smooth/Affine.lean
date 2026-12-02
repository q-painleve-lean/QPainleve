/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smooth morphisms of affine schemes

A standard smooth algebra of relative dimension `n` has a spectrum smooth
of relative dimension `n` over the base ring.
-/

public section

namespace AlgebraicGeometry

universe u

/-- A standard smooth algebra gives a smooth morphism of spectra of the same relative dimension. -/
theorem smoothOfRelativeDimension_spec_algebraMap (n : ℕ) (R A : Type u)
    [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsStandardSmoothOfRelativeDimension n R A] :
    SmoothOfRelativeDimension n (Spec.algebraMap R A) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)
    (Q := RingHom.Locally (@RingHom.IsStandardSmoothOfRelativeDimension n))]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mpr inferInstance)

end AlgebraicGeometry
