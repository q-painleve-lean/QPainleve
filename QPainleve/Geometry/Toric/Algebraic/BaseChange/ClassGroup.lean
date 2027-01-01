/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Basic
public import QPainleve.Geometry.Toric.Algebraic.Fan.Ray
public import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.ClassGroup

/-!
# The Picard group of a regular fan over a factorial coefficient ring

Over a Noetherian factorial domain, every line bundle class on a nonempty regular toric scheme is
represented by an invariant ray divisor, and the relations are precisely the principal divisors of
lattice characters. This file wraps Tau Ceti's `BaseChange.ClassGroup` presentation in the
ray-divisor homomorphism `TauCeti.Toric.Fan.rayChartDivisorToPicard`.

## Main declarations

* `TauCeti.Toric.Fan.rayChartDivisorToPicard`: the additive homomorphism sending a ray-divisor
  coefficient vector to its line bundle class on the toric scheme.
* `TauCeti.Toric.Fan.rayChartDivisorToPicard_eq_classGroupAddEquivLineBundleClass`,
  `TauCeti.Toric.Fan.rayChartDivisorToPicard_single`,
  `TauCeti.Toric.Fan.rayChartDivisorToPicard_apply`: compatibility with Tau Ceti's class-group
  isomorphism and expansion in prime ray classes.
* `TauCeti.Toric.Fan.rayChartDivisorToPicard_surjective` and
  `TauCeti.Toric.Fan.exact_characterDivisor_rayChartDivisorToPicard`: surjectivity and exactness
  with `Fan.characterDivisor`.
-/

public noncomputable section

open AlgebraicGeometry
open TauCeti.AlgebraicGeometry (LineBundleClass)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
  {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (Φ : Fan i) [h₀ : Nonempty Φ.cones] [UniqueFactorizationMonoid R]

/-- The Picard class of a divisor supported on the toric boundary. -/
def rayChartDivisorToPicard (hΦ : Φ.IsRegular) :
    (Φ.Ray → ℤ) →+ Additive (LineBundleClass (Φ.finiteFanScheme R)) :=
  have := hΦ.uniqueFactorizationMonoid_stalk R
  (weilToLineBundleClassHom (Φ.finiteFanScheme R)).comp (Φ.invariantWeilDivisor R)

/-- The Picard class of a ray divisor is the line-bundle class of its invariant Weil divisor. -/
theorem rayChartDivisorToPicard_def (hΦ : Φ.IsRegular) (a : Φ.Ray → ℤ) :
    letI := hΦ.uniqueFactorizationMonoid_stalk R
    Φ.rayChartDivisorToPicard R hΦ a =
      weilToLineBundleClassHom (Φ.finiteFanScheme R) (Φ.invariantWeilDivisor R a) :=
  (rfl)

/-- On ray coefficient vectors, `rayChartDivisorToPicard` factors through Tau Ceti's
combinatorial class group isomorphism `IsRegular.classGroupAddEquivLineBundleClass`. -/
theorem rayChartDivisorToPicard_eq_classGroupAddEquivLineBundleClass
    (hΦ : Φ.IsRegular) (a : Φ.Ray → ℤ) :
    Φ.rayChartDivisorToPicard R hΦ a =
      hΦ.classGroupAddEquivLineBundleClass R (Φ.divisorClass a) := by
  have h := hΦ.classGroupAddEquivLineBundleClass_comp_divisorClass R
  exact (DFunLike.congr_fun h a).symm

/-- A divisor supported on a single ray maps to a multiple of its prime class. -/
@[simp]
theorem rayChartDivisorToPicard_single (hΦ : Φ.IsRegular) [DecidableEq Φ.Ray]
    (ρ : Φ.Ray) (n : ℤ) :
    letI := hΦ.uniqueFactorizationMonoid_stalk R
    Φ.rayChartDivisorToPicard R hΦ (Pi.single ρ n) =
      n • Additive.ofMul (LineBundleClass.primeDivisorClass
        (Φ.rayGenericPoint R ρ)) := by
  have := hΦ.uniqueFactorizationMonoid_stalk R
  rw [LineBundleClass.primeDivisorClass_def]
  refine Eq.trans ?_
    (congrArg (n • ·) (hΦ.classGroupAddEquivLineBundleClass_divisorClass_pi_single R ρ))
  rw [← rayChartDivisorToPicard_eq_classGroupAddEquivLineBundleClass, ← map_zsmul]
  exact congrArg (Φ.rayChartDivisorToPicard R hΦ) (funext fun τ ↦ by simp [Pi.single_apply])

/-- The class of a ray divisor is the sum of the corresponding prime-divisor classes. -/
theorem rayChartDivisorToPicard_apply (hΦ : Φ.IsRegular) [Fintype Φ.Ray] (a : Φ.Ray → ℤ) :
    letI := hΦ.uniqueFactorizationMonoid_stalk R
    Φ.rayChartDivisorToPicard R hΦ a =
      ∑ ρ, a ρ • Additive.ofMul (LineBundleClass.primeDivisorClass
        (Φ.rayGenericPoint R ρ)) := by
  classical
  have := hΦ.uniqueFactorizationMonoid_stalk R
  conv_lhs => rw [← Finset.univ_sum_single a, map_sum]
  exact Finset.sum_congr rfl fun ρ _ ↦ Φ.rayChartDivisorToPicard_single R hΦ ρ (a ρ)

/-- The boundary divisor classes generate the Picard group of a nonempty regular fan. -/
theorem rayChartDivisorToPicard_surjective (hΦ : Φ.IsRegular) :
    Function.Surjective (Φ.rayChartDivisorToPicard R hΦ) :=
  hΦ.surjective_weilToLineBundleClassHom_invariantWeilDivisor R

/-- The character divisor map and the boundary class map are exact. -/
theorem exact_characterDivisor_rayChartDivisorToPicard (hΦ : Φ.IsRegular) :
    Function.Exact Φ.characterDivisor (Φ.rayChartDivisorToPicard R hΦ) :=
  hΦ.exact_characterDivisor_weilToLineBundleClassHom_invariantWeilDivisor R

end TauCeti.Toric.Fan
