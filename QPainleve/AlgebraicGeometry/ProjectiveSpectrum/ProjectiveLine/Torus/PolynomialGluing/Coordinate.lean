/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic

/-! # Gluing with a recovered Laurent action -/

public section

open LaurentPolynomial

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

universe u

variable {R W : Type u} [CommRing R] [AddCommGroup W]

/-- Equality of the Laurent actions and of the two chart subsets gives
equality of the glued bundles, even if the actions are presented by
different module structures. -/
theorem bundle_eq_of_module_eq_of_chart_eq {A : Module R[T;T⁻¹] W} [B : Module R[T;T⁻¹] W]
    (J : letI := A
         PolynomialLattices R W)
    (K : PolynomialLattices R W) (h : A = B)
    (he : ∀ i, (letI := A
                (J.chart i : Set W)) = (K.chart i : Set W)) :
    (letI := A
     J.bundle) = K.bundle := by
  subst A
  have : J = K := PolynomialLattices.ext fun i ↦ by
    let := chartPolynomialModule R W i
    exact SetLike.coe_injective (he i)
  rw [this]

/-- A presentation of the Laurent action by a single automorphism
recovers the same bundle if the automorphism acts by the coordinate
and the polynomial charts agree as sets. -/
theorem bundle_laurentEval_eq_of_T_one_eq_of_chart_eq [Module R W] [B : Module R[T;T⁻¹] W]
    [IsScalarTower R R[T;T⁻¹] W] (K : PolynomialLattices R W) (X : (Module.End R W)ˣ)
    (hX : Algebra.lsmul R R W (T 1 : R[T;T⁻¹]) = X.val)
    (J : letI := Module.compHom W (laurentEval (R := R) X).toRingHom
         PolynomialLattices R W)
    (he : ∀ i, (letI := Module.compHom W (laurentEval (R := R) X).toRingHom
                (J.chart i : Set W)) = (K.chart i : Set W)) :
    (letI := Module.compHom W (laurentEval (R := R) X).toRingHom
     J.bundle) = K.bundle := by
  apply bundle_eq_of_module_eq_of_chart_eq
    (A := Module.compHom W (laurentEval (R := R) X).toRingHom) J K _ he
  rw [← laurentEval_unique X (Algebra.lsmul R R W) hX]
  exact Module.ext' _ _ fun _ _ ↦ rfl

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
