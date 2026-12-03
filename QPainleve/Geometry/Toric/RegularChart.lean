/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import QPainleve.Algebra.MonoidAlgebra.Smooth
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.AffineChart
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Regular

import QPainleve.Algebra.MvPolynomial.Laurent.Factorial
import QPainleve.AlgebraicGeometry.Morphisms.Smooth.Affine
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv

/-!
# Algebraic coordinates of a regular toric chart

The primitive rays of a regular cone extend to a basis of the lattice. The corresponding
affine chart has one polynomial coordinate for each ray and one Laurent coordinate for each
remaining basis vector. The coordinate ring is factorial and is standard smooth of relative
dimension the rank of the lattice.

The construction uses Tau Ceti's `regularDualSemigroupEquiv` and Mathlib's
`AddMonoidAlgebra.curryAlgEquiv`. See Fulton, *Introduction to Toric Varieties*, §2.1.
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
  (AddMonoidAlgebra.domCongr R R (regularDualSemigroupEquiv hi hσ hb)).trans
    (AddMonoidAlgebra.curryAlgEquiv R)

/-- The regular-chart equivalence splits a character into its ray and complementary exponents. -/
@[simp]
theorem affineChartRingEquivMvPolynomial_single (m : dualSemigroup hi σ) (a : R) :
    affineChartRingEquivMvPolynomial hi hσ hb R (AddMonoidAlgebra.single m a) =
      MvPolynomial.monomial (regularDualSemigroupEquiv hi hσ hb m).1
        (AddMonoidAlgebra.single (regularDualSemigroupEquiv hi hσ hb m).2 a) := by
  simp only [affineChartRingEquivMvPolynomial, AlgEquiv.trans_apply,
    AddMonoidAlgebra.domCongr_single, MvPolynomial.monomial]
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

section GlobalSections

open _root_.AlgebraicGeometry

variable (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
  {b : Module.Basis (ToricRay σ ⊕ ι) ℤ N}
  (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ))) (A : Type*) [CommRing A]

/-- The global sections of a regular affine chart in its polynomial and Laurent coordinates. -/
def affineChartSectionsEquivMvPolynomial :
    Γ(Spec (.of (affineChartRing A hi σ)), ⊤) ≃+*
      MvPolynomial (ToricRay σ) (AddMonoidAlgebra A (ι →₀ ℤ)) :=
  (Scheme.ΓSpecIso (.of (affineChartRing A hi σ))).commRingCatIsoToRingEquiv.trans
    (affineChartRingEquivMvPolynomial hi hσ hb A).toRingEquiv

/-- Under `ΓSpecIso`, the equivalence on global sections is the chart ring equivalence. -/
@[simp]
theorem affineChartSectionsEquivMvPolynomial_ΓSpecIso_inv_apply (x : affineChartRing A hi σ) :
    affineChartSectionsEquivMvPolynomial hi hσ hb A
      ((Scheme.ΓSpecIso (.of (affineChartRing A hi σ))).inv x) =
        affineChartRingEquivMvPolynomial hi hσ hb A x := by
  let e := (Scheme.ΓSpecIso (.of (affineChartRing A hi σ))).commRingCatIsoToRingEquiv
  exact congrArg (affineChartRingEquivMvPolynomial hi hσ hb A) (e.apply_symm_apply x)

end GlobalSections

/-- A regular chart over a factorial ring is factorial. -/
theorem IsRegularCone.uniqueFactorizationMonoid_affineChartRing (R : Type*) [CommRing R]
    [UniqueFactorizationMonoid R] (hσ : IsRegularCone i σ) (hi : IsIntegralLattice i) :
    UniqueFactorizationMonoid (affineChartRing R hi σ) := by
  obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
  exact (affineChartRingEquivMvPolynomial hi hσ.toIsToricCone hb R).toMulEquiv.symm
    |>.uniqueFactorizationMonoid inferInstance

/-- The coordinate algebra of a regular cone is standard smooth over the coefficient ring,
of relative dimension the rank of the lattice. -/
theorem IsRegularCone.isStandardSmoothOfRelativeDimension_affineChartRing
    (R : Type*) [CommRing R] (hσ : IsRegularCone i σ) (hi : IsIntegralLattice i) :
    IsStandardSmoothOfRelativeDimension (Module.finrank ℤ N) R (affineChartRing R hi σ) := by
  classical
  obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
  let := ToricRay.finite_of_fg hσ.fg
  let := Fintype.ofFinite (ToricRay σ)
  let A := AddMonoidAlgebra R (Fin l →₀ ℤ)
  let S := MvPolynomial (ToricRay σ) A
  have hdim : Module.finrank ℤ N = Nat.card (ToricRay σ) + l := by
    simpa [Nat.card_sum] using Module.finrank_eq_card_basis b
  have : IsStandardSmoothOfRelativeDimension l R A := by
    simpa [A] using AddMonoidAlgebra.isStandardSmoothOfRelativeDimension_finsupp_int R (Fin l)
  have : IsStandardSmoothOfRelativeDimension (Nat.card (ToricRay σ)) A S :=
    IsStandardSmoothOfRelativeDimension.mvPolynomial A (ToricRay σ)
  have : IsStandardSmoothOfRelativeDimension (Nat.card (ToricRay σ) + l) R S :=
    IsStandardSmoothOfRelativeDimension.trans (n := l) (m := Nat.card (ToricRay σ)) R A S
  rw [hdim]
  exact IsStandardSmoothOfRelativeDimension.of_algEquiv _
    (affineChartRingEquivMvPolynomial hi hσ.toIsToricCone hb R).symm

open _root_.AlgebraicGeometry CategoryTheory in
/-- A regular affine chart is smooth over the coefficient ring of relative dimension the
lattice rank. -/
theorem IsRegularCone.smoothOfRelativeDimension_affineChart
    {R N : Type u} [CommRing R] {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {σ : PointedCone ℝ V} (hσ : IsRegularCone i σ) (hi : IsIntegralLattice i) :
    SmoothOfRelativeDimension (Module.finrank ℤ N)
      (Spec.algebraMap R (affineChartRing R hi σ)) := by
  let := hσ.isStandardSmoothOfRelativeDimension_affineChartRing R hi
  exact smoothOfRelativeDimension_spec_algebraMap _ _ _

end TauCeti.Toric
