/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import QPainleve.AlgebraicGeometry.VectorBundle.Determinant.EulerCharacteristic
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact.LocallyConstantRank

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

include hC in
/-- Euler degree is additive on any proper scheme of dimension at most one. -/
theorem eulerDegree_mul_of_topologicalKrullDim_le_one (a b : LineBundleClass C) :
    eulerDegree k (a * b) = eulerDegree k a + eulerDegree k b := by
  obtain ⟨A, rfl⟩ := mk_surjective a
  obtain ⟨B, rfl⟩ := mk_surjective b
  have h := FiniteLocallyFreeSheaf.eulerCharBelow_tensor_eq_eulerDegree_det_add k hC
    ((InvertibleSheaf.toFiniteLocallyFree C).obj A) A.rank_toFiniteLocallyFree_apply B
  rw [mk_det_toFiniteLocallyFree A,
    Nat.cast_one, one_mul, ObjectProperty.ιOfLE_obj_obj] at h
  rw [← mk_tensorProduct, eulerDegree_mk, eulerDegree_mk k B,
    InvertibleSheaf.eulerDegree_def, InvertibleSheaf.eulerDegree_def k B, ← add_sub_assoc,
    Scheme.Modules.eulerCharBelow_congr k (A.tensorProductObjIso B), h]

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

include hC in
/-- Duality reverses the degree even when the curve is reducible. -/
theorem intersectionNumber_inv_of_topologicalKrullDim_le_one (a : LineBundleClass X) :
    intersectionNumber k i a⁻¹ = -intersectionNumber k i a := by
  simpa only [intersectionNumberHomOfDimLEOne_apply, toMul_neg, toMul_ofMul] using
    map_neg (intersectionNumberHomOfDimLEOne k hC i) (Additive.ofMul a)

end TauCeti.AlgebraicGeometry.LineBundleClass
