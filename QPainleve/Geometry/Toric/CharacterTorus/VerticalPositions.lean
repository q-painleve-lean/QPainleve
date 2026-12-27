/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Determinant.DualCoordinates
public import QPainleve.GroupTheory.GroupAction.CyclicOrbit

/-!
# Signed finite positions for a toric projection

Vertical labels have primitive vectors in the kernel of the base character.
Their two possible signs turn a collision of positions into a ratio on equal rays
or a product on opposite rays. This relates the pairwise tests on centre periods
to the full family of signed finite positions and their translates.
-/

public section

open Module TauCeti

namespace QPainleve.Toric

open MulAction

variable {ι N G : Type*} [AddCommGroup N] (x y : Dual ℤ N) (v : ι → N)

section Position

variable [Group G]

/-- The finite position attached to a vertical label, in the chosen fibre coordinate. -/
def verticalPosition (y : Dual ℤ N) (u : N) (t : G) : G := t ^ (-y u)

/-- Evaluation of the finite position commutes with homomorphisms on the coefficient group. -/
@[simp]
theorem map_verticalPosition {H F : Type*} [Group H] [FunLike F G H] [MonoidHomClass F G H]
    (f : F) (u : N) (t : G) : f (verticalPosition y u t) = verticalPosition y u (f t) :=
  map_zpow f t _

/-- A positive vertical label contributes the reciprocal of its centre. -/
theorem verticalPosition_of_one {u : N} (t : G) (h : y u = 1) :
    verticalPosition y u t = t⁻¹ := by simp [verticalPosition, h]

/-- A negative vertical label contributes its centre. -/
theorem verticalPosition_of_neg_one {u : N} (t : G) (h : y u = -1) :
    verticalPosition y u t = t := by simp [verticalPosition, h]

/-- Changing the complement by a multiple of the base character fixes the finite position. -/
theorem verticalPosition_add_smul {u : N} (hu : x u = 0) (t : G) (n : ℤ) :
    verticalPosition (y + n • x) u t = verticalPosition y u t := by
  simp [verticalPosition, hu]

variable (t : ι → G) (q : G)

/-- Finite positions are indexed by the vertical labels and the integer orbit parameter. -/
def shiftedPosition (p : {i // x (v i) = 0} × ℤ) : G :=
  q ^ p.2 * verticalPosition y (v p.1) (t p.1)

/-- Evaluation commutes with the full family of translates along every vertical label. -/
@[simp]
theorem map_shiftedPosition {H F : Type*} [Group H] [FunLike F G H] [MonoidHomClass F G H]
    (f : F) (p : {i // x (v i) = 0} × ℤ) :
    f (shiftedPosition x y v t q p) = shiftedPosition x y v (f ∘ t) (f q) p := by
  simp [shiftedPosition]

end Position

variable [CommGroup G] (t : ι → G) (q : G)

/-- Shifting a centre by `q^h` moves the position by `q^(-a h)`. -/
theorem verticalPosition_zpow_mul (u : N) (t : G) (h : ℤ) :
    verticalPosition y u (q ^ h * t) = q ^ (-y u * h) * verticalPosition y u t := by
  rw [verticalPosition, verticalPosition, mul_zpow, ← zpow_mul, mul_comm h]

/-- Centre shifts reindex each orbit by the signed change of the index. -/
theorem shiftedPosition_shift (h : ι → ℤ) :
    shiftedPosition x y v (fun i ↦ q ^ h i * t i) q =
      shiftedPosition x y v t q ∘
        Equiv.prodCongrRight (fun i ↦ Equiv.addRight (-y (v i.val) * h i.val)) := by
  funext p
  simp [shiftedPosition, verticalPosition_zpow_mul, zpow_add, mul_assoc]

/-- Orbit separation is unchanged by any integral shifts of the labelled centres. -/
theorem injective_shiftedPosition_shift_iff (h : ι → ℤ) :
    Function.Injective (shiftedPosition x y v (fun i ↦ q ^ h i * t i) q) ↔
      Function.Injective (shiftedPosition x y v t q) := by
  rw [shiftedPosition_shift, Equiv.injective_comp]

variable {x y v t q} (e : Basis (Fin 2) ℤ N)

/-- The orbit test for two vertical labels, in terms of the two centre expressions.
The first test is active for equal rays, the second for opposite rays. -/
theorem disjoint_vertical_orbit_iff (h : e.dualBasis.det ![x, y] = 1) {u z : N}
    (hu : IsPrimitive u) (hz : IsPrimitive z) (hu₀ : x u = 0) (hz₀ : x z = 0) (s t q : G) :
    Disjoint (orbit (Subgroup.zpowers q) (verticalPosition y u s))
      (orbit (Subgroup.zpowers q) (verticalPosition y z t)) ↔
      (u = z → s / t ∉ Subgroup.zpowers q) ∧ (u = -z → s * t ∉ Subgroup.zpowers q) := by
  have heq : u = z ↔ y u = y z := ⟨congrArg y, e.eq_of_vertical_of_apply_eq h hu₀ hz₀⟩
  have hneg : u = -z ↔ y u = -y z := by
    rw [← map_neg]
    exact ⟨congrArg y, e.eq_of_vertical_of_apply_eq h hu₀ (by simp [hz₀])⟩
  have hinv (a b : G) : a⁻¹ * b ∈ Subgroup.zpowers q ↔ a * b⁻¹ ∈ Subgroup.zpowers q := by
    rw [← (Subgroup.zpowers q).inv_mem_iff, mul_inv, inv_inv]
  rw [disjoint_orbit_zpowers_iff, heq, hneg]
  rcases e.eq_one_or_neg_one_of_vertical h hu hu₀ with h₁ | h₁ <;>
    rcases e.eq_one_or_neg_one_of_vertical h hz hz₀ with h₂ | h₂ <;>
    simp [verticalPosition, h₁, h₂, div_eq_mul_inv, hinv]

/-- A multiplier of infinite order separates all integer translates exactly when the
same-ray ratio and opposite-ray product tests hold on distinct vertical labels. -/
theorem injective_shiftedPosition_iff (h : e.dualBasis.det ![x, y] = 1)
    (hv : ∀ i, x (v i) = 0 → IsPrimitive (v i)) (hq : ¬IsOfFinOrder q) :
    Function.Injective (shiftedPosition x y v t q) ↔
      ∀ i j, i ≠ j → x (v i) = 0 → x (v j) = 0 →
        (v i = v j → t i / t j ∉ Subgroup.zpowers q) ∧
        (v i = -v j → t i * t j ∉ Subgroup.zpowers q) := by
  unfold shiftedPosition
  simp only [← smul_eq_mul]
  rw [injective_zpow_smul_iff (fun i : {i // x (v i) = 0} ↦
    verticalPosition y (v i) (t i)) hq]
  constructor
  · intro hs i j hij hi hj
    exact (disjoint_vertical_orbit_iff e h (hv i hi) (hv j hj) hi hj _ _ _).mp
      (hs (show (⟨i, hi⟩ : {k // x (v k) = 0}) ≠ ⟨j, hj⟩ from
        fun he ↦ hij (congrArg Subtype.val he)))
  · intro hs i j hij
    exact (disjoint_vertical_orbit_iff e h (hv _ i.property) (hv _ j.property)
      i.property j.property _ _ _).mpr
      (hs _ _ (fun he ↦ hij (Subtype.ext he)) i.property j.property)

end QPainleve.Toric
