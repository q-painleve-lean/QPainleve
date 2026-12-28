/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Interpolation.SimplePole.Pencil

/-!
# Image and residue conditions at interpolation nodes

The adjugate at a node annihilates its incidence hyperplane, with no
separation hypothesis. At a separated node that hyperplane is exactly the
image of the pencil and the kernel of the adjugate.
-/

public noncomputable section

open Matrix
open scoped Matrix

namespace QPainleve.SimplePole

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    {C : Matrix I I R} (z : I → R) (hC : IsUnit C.det) (i : I)
include hC

/-- Only the coordinate of the selected node survives in the residue numerator. -/
theorem adjugate_pencil_mulVec_eq_zero_iff (v : I → R) :
    (pencil C z (z i) 1).adjugate *ᵥ v = 0 ↔
      (∏ j ∈ Finset.univ.erase i, (z i - z j)) * (C *ᵥ v) i = 0 := by
  rw [← (Matrix.mulVec_injective_of_isUnit (C.isUnit_iff_isUnit_det.mpr hC)).eq_iff,
    mulVec_zero, mulVec_mulVec, mul_adjugate_pencil z _ _ hC, ← mulVec_mulVec]
  simp only [one_mul, funext_iff, mulVec_diagonal, Pi.zero_apply]
  refine ⟨fun h ↦ h i, fun h j ↦ ?_⟩
  by_cases hj : i = j
  · subst j
    exact h
  · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
      (sub_self (z i)), zero_mul]

/-- At a collision the full adjugate vanishes. -/
theorem adjugate_pencil_eq_zero_of_collision {j : I} (hne : j ≠ i) (h : z i = z j) :
    (pencil C z (z i) 1).adjugate = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [zero_mulVec, adjugate_pencil_mulVec_eq_zero_iff z hC i,
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      (sub_eq_zero.mpr h), zero_mul]

/-- Every matrix with image in the given hyperplane satisfies the pole equation. -/
theorem adjugate_pencil_mul_eq_zero {J : Type*} [Fintype J] {B : Matrix I J R}
    (hB : LinearMap.range B.mulVecLin ≤ rowKernel C i) :
    (pencil C z (z i) 1).adjugate * B = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [zero_mulVec, ← mulVec_mulVec, adjugate_pencil_mulVec_eq_zero_iff z hC i,
    (mem_rowKernel_iff C i (B *ᵥ v)).mp (hB ⟨v, rfl⟩), mul_zero]

/-- For a separated node the residue kernel is precisely the incidence hyperplane. -/
theorem ker_adjugate_pencil (hsep : ∀ j, j ≠ i → IsLeftRegular (z i - z j)) :
    LinearMap.ker (pencil C z (z i) 1).adjugate.mulVecLin = rowKernel C i := by
  have hu : IsLeftRegular (∏ j ∈ Finset.univ.erase i, (z i - z j)) :=
    IsLeftRegular.prod fun j hj ↦ hsep j (Finset.mem_erase.mp hj).1
  ext v
  rw [LinearMap.mem_ker, Matrix.coe_mulVecLin, adjugate_pencil_mulVec_eq_zero_iff z hC i,
    mem_rowKernel_iff]
  exact ⟨fun h ↦ hu (h.trans (mul_zero _).symm), fun h ↦ by rw [h, mul_zero]⟩

/-- The image is cut out by all the rows at vanishing factors, including repeated
nodes, provided all other factors are units. -/
theorem mem_range_pencil_iff (x y : R) (h : ∀ j, x - y * z j ≠ 0 → IsUnit (x - y * z j))
    (v : I → R) :
    v ∈ LinearMap.range (pencil C z x y).mulVecLin ↔
      ∀ j, x - y * z j = 0 → v ∈ rowKernel C j := by
  constructor
  · rintro ⟨w, rfl⟩ j hj
    rw [mem_rowKernel_iff, Matrix.coe_mulVecLin, mulVec_mulVec, mul_pencil z _ _ hC,
      ← mulVec_mulVec, mulVec_diagonal, hj, zero_mul]
  intro hv
  let w := fun j ↦ Ring.inverse (x - y * z j) * (C *ᵥ v) j
  refine ⟨C⁻¹ *ᵥ w, ?_⟩
  apply Matrix.mulVec_injective_of_isUnit (C.isUnit_iff_isUnit_det.mpr hC)
  rw [Matrix.coe_mulVecLin, mulVec_mulVec, mul_pencil z _ _ hC, ← mulVec_mulVec,
    mulVec_mulVec w C C⁻¹, C.mul_nonsing_inv hC, one_mulVec]
  ext j
  rw [mulVec_diagonal]
  change (x - y * z j) * (Ring.inverse _ * _) = _
  by_cases hj : x - y * z j = 0
  · rw [hj, zero_mul, (mem_rowKernel_iff _ _ _).mp (hv j hj)]
  · rw [← mul_assoc, Ring.mul_inverse_cancel _ (h j hj), one_mul]

/-- The pencil surjects onto the incidence hyperplane at a separated node. -/
theorem range_pencil (hsep : ∀ j, j ≠ i → IsUnit (z i - z j)) :
    LinearMap.range (pencil C z (z i) 1).mulVecLin = rowKernel C i := by
  have h : ∀ j, z i - 1 * z j ≠ 0 → IsUnit (z i - 1 * z j) := by
    intro j hj
    rw [one_mul]
    exact hsep j fun he ↦ hj (by rw [he, one_mul, sub_self])
  ext v
  rw [mem_range_pencil_iff z hC _ _ h]
  refine ⟨fun hv ↦ hv i (by simp), fun hv j hj ↦ ?_⟩
  by_cases he : j = i
  · exact he.symm ▸ hv
  · rw [one_mul] at hj
    have hu := hsep j he
    rw [hj] at hu
    rw [mem_rowKernel_iff]
    exact (hu.mul_right_inj.mp (by rw [zero_mul, zero_mul]) : (C *ᵥ v) j = 0)

omit hC in
/-- In the right factor gauge coordinates this recovers
`Matrix.GeneralLinearGroup.mem_range_mulVecLin_rightFactorGauge_conj_diagonal_iff`
for nonzero points, including collisions. -/
theorem mem_range_rightFactorGauge_iff {K : Type*} [Field K] (V : GL I K)
    (a : I → K) (u : Kˣ) (v : I → K) :
    v ∈ LinearMap.range (Matrix.rightFactorGauge (u : K) (nodeMatrix V.val a)).mulVecLin ↔
      ∀ i, a i = u → v ∈ rowKernel V.val i := by
  rw [← pencil_eq_rightFactorGauge,
    mem_range_pencil_iff a (V.val.isUnit_iff_isUnit_det.mp V.isUnit) _ _
      (fun _ h ↦ isUnit_iff_ne_zero.mpr h)]
  have he (j : I) : 1 - (u : K)⁻¹ * a j = 0 ↔ a j = u := by
    rw [sub_eq_zero, eq_comm, inv_mul_eq_iff_eq_mul₀ u.ne_zero, mul_one]
  simp only [he]

end QPainleve.SimplePole
