/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Determinant.Dual.Coordinates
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

variable [DivInvMonoid G]

/-- The finite position attached to a vertical label, in the chosen fibre coordinate. -/
def verticalPosition (y : Dual ℤ N) (u : N) (t : G) : G := t ^ (-y u)

theorem verticalPosition_def (u : N) (t : G) : verticalPosition y u t = t ^ (-y u) := (rfl)

/-- A positive vertical label contributes the reciprocal of its centre. -/
@[simp]
theorem verticalPosition_of_one {u : N} (t : G) (h : y u = 1) :
    verticalPosition y u t = t⁻¹ := by
  rw [verticalPosition, h, show (-1 : ℤ) = Int.negSucc 0 by rfl, zpow_negSucc]
  simp

/-- A negative vertical label contributes its centre. -/
@[simp]
theorem verticalPosition_of_neg_one {u : N} (t : G) (h : y u = -1) :
    verticalPosition y u t = t := by simp [verticalPosition, h]

/-- Changing the complement by a multiple of the base character fixes the finite position. -/
@[simp]
theorem verticalPosition_add_smul {u : N} (hu : x u = 0) (t : G) (n : ℤ) :
    verticalPosition (y + n • x) u t = verticalPosition y u t := by
  simp [verticalPosition, hu]

variable (t : ι → G) (q : G)

/-- Finite positions are indexed by the vertical labels and the integer orbit parameter. -/
def shiftedPosition (p : {i // x (v i) = 0} × ℤ) : G :=
  q ^ p.2 * verticalPosition y (v p.1) (t p.1)

theorem shiftedPosition_apply (p : {i // x (v i) = 0} × ℤ) :
    shiftedPosition x y v t q p =
      q ^ p.2 * verticalPosition y (v p.1) (t p.1) := (rfl)

end Position

section Map

variable [Group G] (t : ι → G) (q : G)

/-- Evaluation of the finite position commutes with homomorphisms on the coefficient group. -/
@[simp]
theorem map_verticalPosition {H F : Type*} [DivisionMonoid H] [FunLike F G H] [MonoidHomClass F G H]
    (f : F) (u : N) (t : G) : f (verticalPosition y u t) = verticalPosition y u (f t) :=
  map_zpow f t _

/-- Evaluation commutes with the full family of translates along every vertical label. -/
@[simp]
theorem map_shiftedPosition {H F : Type*} [DivisionMonoid H] [FunLike F G H] [MonoidHomClass F G H]
    (f : F) (p : {i // x (v i) = 0} × ℤ) :
    f (shiftedPosition x y v t q p) = shiftedPosition x y v (f ∘ t) (f q) p := by
  simp [shiftedPosition]

end Map

/-- Shifting a centre by `q^h` moves the position by `q^(-a h)`. -/
theorem verticalPosition_zpow_mul [DivisionCommMonoid G] (q : G) (u : N) (t : G) (h : ℤ) :
    verticalPosition y u (q ^ h * t) = q ^ (-y u * h) * verticalPosition y u t := by
  rw [verticalPosition, verticalPosition, mul_zpow, ← zpow_mul, mul_comm h]

variable [CommGroup G] (t : ι → G) (q : G)

/-- Centre shifts reindex each orbit by the signed change of the index. -/
theorem shiftedPosition_shift (h : ι → ℤ) :
    shiftedPosition x y v (fun i ↦ q ^ h i * t i) q =
      shiftedPosition x y v t q ∘
        Equiv.prodCongrRight (fun i ↦ Equiv.addRight (-y (v i.val) * h i.val)) := by
  funext p
  simp [shiftedPosition, verticalPosition_zpow_mul, zpow_add, mul_assoc]

/-- Orbit separation is unchanged by any integral shifts of the labelled centres. -/
@[simp]
theorem injective_shiftedPosition_shift_iff (h : ι → ℤ) :
    Function.Injective (shiftedPosition x y v (fun i ↦ q ^ h i * t i) q) ↔
      Function.Injective (shiftedPosition x y v t q) := by
  rw [shiftedPosition_shift, Equiv.injective_comp]

variable {x y v t q} (e : Basis (Fin 2) ℤ N)

/-- The orbit test for two vertical labels, in terms of the two centre expressions.
The first test is active for equal rays, the second for opposite rays. -/
theorem disjoint_vertical_orbit_iff (h : IsUnit (e.dualBasis.det ![x, y])) {u z : N}
    (hu : IsPrimitive u) (hz : IsPrimitive z) (hu₀ : x u = 0) (hz₀ : x z = 0) (s t q : G) :
    Disjoint (orbit (Subgroup.zpowers q) (verticalPosition y u s))
      (orbit (Subgroup.zpowers q) (verticalPosition y z t)) ↔
      (u = z → s / t ∉ Subgroup.zpowers q) ∧ (u = -z → s * t ∉ Subgroup.zpowers q) := by
  have heq : u = z ↔ y u = y z := ⟨congrArg y, e.eq_of_dual_det_isUnit h (hu₀.trans hz₀.symm)⟩
  have hneg : u = -z ↔ y u = -y z := by
    rw [← map_neg]
    exact ⟨congrArg y, e.eq_of_dual_det_isUnit h (by simp [hu₀, hz₀])⟩
  have hinv (a b : G) : a⁻¹ * b ∈ Subgroup.zpowers q ↔ a * b⁻¹ ∈ Subgroup.zpowers q := by
    rw [inv_mul_eq_div, ← div_eq_mul_inv, Subgroup.div_mem_comm_iff]
  rw [disjoint_orbit_subgroup_iff, heq, hneg]
  rcases e.eq_one_or_neg_one_of_vertical h hu hu₀ with h₁ | h₁ <;>
    rcases e.eq_one_or_neg_one_of_vertical h hz hz₀ with h₂ | h₂ <;>
    simp [verticalPosition, h₁, h₂, div_eq_mul_inv, hinv]

/-- A multiplier of infinite order separates all integer translates exactly when the
same-ray ratio and opposite-ray product tests hold on distinct vertical labels. -/
theorem injective_shiftedPosition_iff (h : IsUnit (e.dualBasis.det ![x, y]))
    (hv : ∀ i, x (v i) = 0 → IsPrimitive (v i)) (hq : ¬IsOfFinOrder q) :
    Function.Injective (shiftedPosition x y v t q) ↔
      ∀ i, x (v i) = 0 → ∀ j, x (v j) = 0 → i ≠ j →
        (v i = v j → t i / t j ∉ Subgroup.zpowers q) ∧
        (v i = -v j → t i * t j ∉ Subgroup.zpowers q) := by
  let ξ (i : ι) := verticalPosition y (v i) (t i)
  unfold shiftedPosition
  simp only [← smul_eq_mul]
  rw [injective_zpow_smul_iff_pairwise (fun i : {i // x (v i) = 0} ↦ ξ i) hq]
  refine (pairwise_subtype_iff_pairwise_set {i | x (v i) = 0} (fun i j ↦
      Disjoint (orbit (Subgroup.zpowers q) (ξ i)) (orbit (Subgroup.zpowers q) (ξ j)))).trans ?_
  exact forall_congr' fun i ↦ forall_congr' fun hi ↦ forall_congr' fun j ↦
    forall_congr' fun hj ↦ forall_congr' fun _ ↦
      disjoint_vertical_orbit_iff e h (hv i hi) (hv j hj) hi hj _ _ _

end QPainleve.Toric
