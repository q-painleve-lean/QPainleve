/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.RegularChart

/-!
# Polynomial coordinates of a regular toric chart

Currying Tau Ceti's `regularChartRingEquiv` presents the coordinate ring of a regular toric chart
as a multivariate polynomial ring in the ray variables over the Laurent algebra of the
complementary torus variables.
-/

public noncomputable section

open Algebra

namespace TauCeti.Toric

universe u

variable {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V}

section Coordinates

variable (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
  {b : Module.Basis (ToricRay σ ⊕ ι) ℤ N}
  (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ)))

variable (R : Type*) [CommSemiring R]

/-- In a basis extending the primitive rays, the affine chart is polynomial in the ray
variables over the Laurent algebra of the complementary variables. -/
def affineChartRingEquivMvPolynomial :
    affineChartRing R hi σ ≃ₐ[R] MvPolynomial (ToricRay σ) (AddMonoidAlgebra R (ι →₀ ℤ)) :=
  (regularChartRingEquiv R hi hσ hb).trans (AddMonoidAlgebra.curryAlgEquiv R)

/-- The regular-chart equivalence splits a character into its ray and complementary exponents. -/
@[simp]
theorem affineChartRingEquivMvPolynomial_single (m : dualSemigroup hi σ) (a : R) :
    affineChartRingEquivMvPolynomial hi hσ hb R (AddMonoidAlgebra.single m a) =
      MvPolynomial.monomial (regularDualSemigroupEquiv hi hσ hb m).1
        (AddMonoidAlgebra.single (regularDualSemigroupEquiv hi hσ hb m).2 a) := by
  simp only [affineChartRingEquivMvPolynomial, AlgEquiv.trans_apply,
    regularChartRingEquiv_single, MvPolynomial.monomial]
  exact AddMonoidAlgebra.curryAlgEquiv_single (R := R) _ _ _

/-- The coordinate character of a primitive ray is its polynomial variable. -/
theorem affineChartRingEquivMvPolynomial_rayCoord (ρ : ToricRay σ) :
    affineChartRingEquivMvPolynomial hi hσ hb R
      (AddMonoidAlgebra.single (dualSemigroupCoord hi hσ hb (Sum.inl ρ)) (1 : R)) =
      MvPolynomial.X ρ := by
  have h := (regularDualSemigroupEquiv hi hσ hb).apply_symm_apply (Finsupp.single ρ 1, 0)
  rw [regularDualSemigroupEquiv_symm_apply_single_zero] at h
  rw [affineChartRingEquivMvPolynomial_single, h,
    ← AddMonoidAlgebra.one_def, ← MvPolynomial.X_pow_eq_monomial, pow_one]

end Coordinates

end TauCeti.Toric
