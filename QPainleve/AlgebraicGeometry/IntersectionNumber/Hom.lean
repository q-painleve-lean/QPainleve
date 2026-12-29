/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import QPainleve.AlgebraicGeometry.LineBundle.EulerDegree

/-!
# Intersection with a possibly reducible curve

The twist formula in rank one makes the Euler degree additive even for nonreduced curves.
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] (hC : topologicalKrullDim C ≤ 1)

variable {X : Scheme.{u}} (i : C ⟶ X)

/-- Intersection with a proper scheme of dimension at most one, as a homomorphism on
the additively written Picard group. -/
def intersectionNumberHomOfDimLEOne : Additive (LineBundleClass X) →+ ℤ :=
  AddMonoidHom.mk' (fun a ↦ intersectionNumber k i a.toMul) fun a b ↦ by
    simp only [toMul_add, intersectionNumber_def, pullback_mul]
    exact eulerDegree_mul_of_topologicalKrullDim_le_one k hC _ _

@[simp]
lemma intersectionNumberHomOfDimLEOne_apply (a : Additive (LineBundleClass X)) :
    intersectionNumberHomOfDimLEOne k hC i a = intersectionNumber k i a.toMul :=
  (rfl)

include hC

@[simp]
theorem intersectionNumber_mul_of_topologicalKrullDim_le_one (a b : LineBundleClass X) :
    intersectionNumber k i (a * b) = intersectionNumber k i a + intersectionNumber k i b :=
  map_add (intersectionNumberHomOfDimLEOne k hC i) (Additive.ofMul a) (Additive.ofMul b)

@[simp]
theorem intersectionNumber_pow_of_topologicalKrullDim_le_one (a : LineBundleClass X) (n : ℕ) :
    intersectionNumber k i (a ^ n) = n * intersectionNumber k i a := by
  simpa only [intersectionNumberHomOfDimLEOne_apply, toMul_nsmul, toMul_ofMul, nsmul_eq_mul] using
    map_nsmul (intersectionNumberHomOfDimLEOne k hC i) n (Additive.ofMul a)

@[simp]
theorem intersectionNumber_zpow_of_topologicalKrullDim_le_one (a : LineBundleClass X) (n : ℤ) :
    intersectionNumber k i (a ^ n) = n * intersectionNumber k i a := by
  simpa only [intersectionNumberHomOfDimLEOne_apply, toMul_zsmul, toMul_ofMul, smul_eq_mul] using
    map_zsmul (intersectionNumberHomOfDimLEOne k hC i) n (Additive.ofMul a)

@[simp]
theorem intersectionNumber_prod_of_topologicalKrullDim_le_one {α : Type*} (s : Finset α)
    (a : α → LineBundleClass X) :
    intersectionNumber k i (∏ j ∈ s, a j) = ∑ j ∈ s, intersectionNumber k i (a j) := by
  simpa only [intersectionNumberHomOfDimLEOne_apply, toMul_sum, toMul_ofMul] using
    map_sum (intersectionNumberHomOfDimLEOne k hC i) (fun j ↦ Additive.ofMul (a j)) s

/-- Duality reverses the degree even when the curve is reducible. -/
@[simp]
theorem intersectionNumber_inv_of_topologicalKrullDim_le_one (a : LineBundleClass X) :
    intersectionNumber k i a⁻¹ = -intersectionNumber k i a := by
  simpa only [intersectionNumberHomOfDimLEOne_apply, toMul_neg, toMul_ofMul] using
    map_neg (intersectionNumberHomOfDimLEOne k hC i) (Additive.ofMul a)

end TauCeti.AlgebraicGeometry.LineBundleClass
