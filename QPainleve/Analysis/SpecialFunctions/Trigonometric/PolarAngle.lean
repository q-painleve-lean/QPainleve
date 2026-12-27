/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import QPainleve.LinearAlgebra.Determinant.Dual

import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import QPainleve.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Polar angles in the real coordinate plane

Use the positive first coordinate axis as the origin of angles and take values in
`[0, 2π)`. The determinants of pairs of vectors describe their angular order.
-/

public section

open Module

namespace QPainleve

local notation "axis" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "upperAngle(" x ")" => InnerProductGeometry.angle axis (WithLp.toLp 2 x)

private theorem norm_toLp_pos {x : Fin 2 → ℝ} (hx : x ≠ 0) : 0 < ‖WithLp.toLp 2 x‖ :=
  norm_pos_iff.mpr fun h ↦ hx (by
    simpa using congrArg (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ)) h)

private theorem norm_mul_cos_upperAngle (x : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 x‖ * Real.cos (upperAngle(x)) = x 0 := by
  simpa [PiLp.norm_single, EuclideanSpace.inner_single_left, mul_comm] using
    InnerProductGeometry.cos_angle_mul_norm_mul_norm axis (WithLp.toLp 2 x)

private theorem norm_mul_sin_upperAngle (x : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 x‖ * Real.sin (upperAngle(x)) = |x 1| := by
  have h := InnerProductGeometry.sin_angle_mul_norm_mul_norm axis (WithLp.toLp 2 x)
  rw [PiLp.norm_single, norm_one, one_mul, real_inner_self_eq_norm_mul_norm,
    real_inner_self_eq_norm_mul_norm, PiLp.norm_single, norm_one, one_mul, one_mul,
    EuclideanSpace.inner_single_left] at h
  simp only [map_one, one_mul, ← sq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, add_sub_cancel_left, Real.sqrt_sq_eq_abs] at h
  exact (mul_comm _ _).trans h

private theorem upperAngle_bounds_of_negative {x : Fin 2 → ℝ} (hx : x 1 < 0) :
    0 < upperAngle(x) ∧ upperAngle(x) < Real.pi := by
  have hs : 0 < Real.sin (upperAngle(x)) :=
    pos_of_mul_pos_right (by rw [norm_mul_sin_upperAngle, abs_of_neg hx]; linarith)
      (norm_nonneg _)
  have hn : 0 ≤ upperAngle(x) := InnerProductGeometry.angle_nonneg _ _
  have hπ : upperAngle(x) ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  refine ⟨hn.lt_of_ne fun h ↦ ?_, hπ.lt_of_ne fun h ↦ ?_⟩
  · rw [← h, Real.sin_zero] at hs
    exact lt_irrefl 0 hs
  · rw [h, Real.sin_pi] at hs
    exact lt_irrefl 0 hs

/-- Counterclockwise angle from the positive first coordinate axis, in `[0, 2π)`.
The zero vector has angle `π / 2`. -/
noncomputable def polarAngle (x : Fin 2 → ℝ) : ℝ :=
  if x 1 < 0 then 2 * Real.pi - upperAngle(x) else upperAngle(x)

@[simp]
theorem polarAngle_zero : polarAngle 0 = Real.pi / 2 := by
  simp [polarAngle, InnerProductGeometry.angle_zero_right]

/-- The polar angle is measured from the first positive axis. -/
@[simp] theorem polarAngle_single_zero_one :
    polarAngle (Pi.single (0 : Fin 2) 1) = 0 := by
  rw [polarAngle, ite_eq_right (by simp)]
  have he : WithLp.toLp 2 (Pi.single (0 : Fin 2) (1 : ℝ)) = axis := by
    ext j
    simp [Pi.single_apply]
  rw [he]
  exact InnerProductGeometry.angle_self (by simp)

/-- Scaling a vector by a positive real number preserves its polar angle. -/
@[simp]
theorem polarAngle_smul_of_pos (x : Fin 2 → ℝ) {c : ℝ} (hc : 0 < c) :
    polarAngle (c • x) = polarAngle x := by
  simp only [polarAngle, Pi.smul_apply, smul_neg_iff_of_pos_left hc, WithLp.toLp_smul,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hc]

/-- The polar angle lies in the first full turn. -/
theorem polarAngle_bounds (x : Fin 2 → ℝ) :
    0 ≤ polarAngle x ∧ polarAngle x < 2 * Real.pi := by
  by_cases h : x 1 < 0
  · rw [polarAngle, ite_eq_left h]
    obtain ⟨h₀, hπ⟩ := upperAngle_bounds_of_negative h
    constructor <;> linarith [Real.pi_pos]
  · rw [polarAngle, ite_eq_right h]
    have hπ : upperAngle(x) ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
    exact ⟨InnerProductGeometry.angle_nonneg _ _, by linarith [Real.pi_pos]⟩

/-- The polar angle lies in the first half-turn exactly in the closed upper half-plane. -/
theorem polarAngle_le_pi_iff (x : Fin 2 → ℝ) : polarAngle x ≤ Real.pi ↔ 0 ≤ x 1 := by
  by_cases h : x 1 < 0
  · rw [polarAngle, ite_eq_left h]
    have hπ := (upperAngle_bounds_of_negative h).2
    exact iff_of_false (by linarith) h.not_ge
  · rw [polarAngle, ite_eq_right h]
    exact iff_of_true (InnerProductGeometry.angle_le_pi _ _) (le_of_not_gt h)

/-- The Euclidean norm times the cosine recovers the first coordinate. -/
theorem norm_mul_cos_polarAngle (x : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 x‖ * Real.cos (polarAngle x) = x 0 := by
  unfold polarAngle
  split <;> simp only [Real.cos_two_pi_sub, norm_mul_cos_upperAngle]

/-- The Euclidean norm times the sine recovers the second coordinate. -/
theorem norm_mul_sin_polarAngle (x : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 x‖ * Real.sin (polarAngle x) = x 1 := by
  unfold polarAngle
  split
  · rw [Real.sin_two_pi_sub, mul_neg, norm_mul_sin_upperAngle, abs_of_neg ‹_›, neg_neg]
  · rw [norm_mul_sin_upperAngle, abs_of_nonneg (le_of_not_gt ‹_›)]

/-- Nonzero vectors have equal polar angles exactly when they differ by a positive scalar. -/
theorem polarAngle_eq_iff_eq_pos_smul {x y : Fin 2 → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    polarAngle x = polarAngle y ↔ ∃ c : ℝ, 0 < c ∧ x = c • y := by
  constructor
  · intro h
    refine ⟨_, div_pos (norm_toLp_pos hx) (norm_toLp_pos hy), ?_⟩
    funext j
    fin_cases j
    · change x 0 = (‖WithLp.toLp 2 x‖ / ‖WithLp.toLp 2 y‖) * y 0
      rw [← norm_mul_cos_polarAngle x, ← norm_mul_cos_polarAngle y, h]
      field_simp [(norm_toLp_pos hy).ne']
    · change x 1 = (‖WithLp.toLp 2 x‖ / ‖WithLp.toLp 2 y‖) * y 1
      rw [← norm_mul_sin_polarAngle x, ← norm_mul_sin_polarAngle y, h]
      field_simp [(norm_toLp_pos hy).ne']
  · rintro ⟨c, hc, rfl⟩
    exact polarAngle_smul_of_pos y hc

local notation "det₂" => Module.Basis.detDualEquiv (Pi.basisFun _ (Fin 2))

/-- The standard determinant is the product of the Euclidean norms times the sine of
the directed angle difference. -/
theorem det₂_eq_sin (x y : Fin 2 → ℝ) :
    det₂ x y = (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) *
      Real.sin (polarAngle y - polarAngle x) := by
  rw [Real.sin_sub]
  simp only [Basis.detDualEquiv_pi_basisFun]
  rw [← norm_mul_cos_polarAngle x, ← norm_mul_sin_polarAngle x,
    ← norm_mul_cos_polarAngle y, ← norm_mul_sin_polarAngle y]
  ring

/-- A positive determinant gives a counterclockwise step of less than a half-turn.
Add a full turn to the second angle when going from the lower to the closed upper half-plane. -/
theorem polarAngle_step {x y : Fin 2 → ℝ} (hxy : 0 < det₂ x y) :
    if x 1 < 0 ∧ 0 ≤ y 1 then
      0 < polarAngle y + 2 * Real.pi - polarAngle x ∧
        polarAngle y + 2 * Real.pi - polarAngle x < Real.pi
    else
      0 < polarAngle y - polarAngle x ∧ polarAngle y - polarAngle x < Real.pi := by
  rw [det₂_eq_sin] at hxy
  have hs := pos_of_mul_pos_right hxy (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hx := polarAngle_bounds x
  have hy := polarAngle_bounds y
  by_cases hyx : polarAngle y < polarAngle x
  · have hsin : 0 < Real.sin (polarAngle y + 2 * Real.pi - polarAngle x) := by
      rwa [add_sub_right_comm, Real.sin_add_two_pi]
    have hgap :=
      (Real.sin_pos_iff_of_nonneg_of_lt_two_pi (by linarith [hy.1]) (by linarith)).mp hsin
    have h₁ : Real.pi < polarAngle x := by linarith [hy.1, hgap.2]
    have h₂ : polarAngle y ≤ Real.pi := by linarith [hx.2, hgap.2]
    have hx' : x 1 < 0 := lt_of_not_ge fun h ↦ h₁.not_ge ((polarAngle_le_pi_iff x).mpr h)
    simp [hx', (polarAngle_le_pi_iff y).mp h₂, hgap]
  · have hgap :=
      (Real.sin_pos_iff_of_nonneg_of_lt_two_pi (by linarith) (by linarith [hx.1, hy.2])).mp hs
    have hn : ¬ (x 1 < 0 ∧ 0 ≤ y 1) := fun ⟨hx', hy'⟩ ↦
      ((polarAngle_le_pi_iff x).not.mpr hx'.not_ge)
        ((le_of_not_gt hyx).trans ((polarAngle_le_pi_iff y).mpr hy'))
    simp [hn, hgap]

/-- Between two directions less than a half-turn apart, the closed angular interval is
characterized by two nonnegative determinants. -/
theorem det₂_nonneg_iff_mem_angleInterval {x y v : Fin 2 → ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hv : v ≠ 0) {a b : ℝ}
    (ha : a = polarAngle x) (hb : b = polarAngle y ∨ b = polarAngle y + 2 * Real.pi)
    (hab : 0 < b - a ∧ b - a < Real.pi) :
    0 ≤ det₂ x v ∧ 0 ≤ det₂ v y ↔
      ∃ t : ℝ, (t = polarAngle v ∨ t = polarAngle v + 2 * Real.pi) ∧ a ≤ t ∧ t ≤ b := by
  have hn : ∀ w : Fin 2 → ℝ, w ≠ 0 → 0 < ‖WithLp.toLp 2 w‖ :=
    fun _ ↦ norm_toLp_pos
  -- Lift the direction into the full turn starting at the first ray.
  let t := if polarAngle v < a then polarAngle v + 2 * Real.pi else polarAngle v
  have ht : t = polarAngle v ∨ t = polarAngle v + 2 * Real.pi := by
    unfold t
    split <;> simp
  have hta : a ≤ t ∧ t < a + 2 * Real.pi := by
    have hx' := polarAngle_bounds x
    have hv' := polarAngle_bounds v
    unfold t
    split <;> constructor <;> linarith
  have hsin₁ (s : ℝ) (hs : s = polarAngle v ∨ s = polarAngle v + 2 * Real.pi) :
      Real.sin (s - a) = Real.sin (polarAngle v - polarAngle x) := by
    rcases hs with rfl | rfl <;> simp [ha, add_sub_right_comm, Real.sin_add_two_pi]
  have hsin₂ (s : ℝ) (hs : s = polarAngle v ∨ s = polarAngle v + 2 * Real.pi) :
      Real.sin (b - s) = Real.sin (polarAngle y - polarAngle v) := by
    rcases hb with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp [add_sub_right_comm, sub_add_eq_sub_sub, Real.sin_add_two_pi, Real.sin_sub_two_pi]
  rw [det₂_eq_sin, det₂_eq_sin, mul_nonneg_iff_of_pos_left (mul_pos (hn _ hx) (hn _ hv)),
    mul_nonneg_iff_of_pos_left (mul_pos (hn _ hv) (hn _ hy))]
  constructor
  · rw [← hsin₁ t ht, ← hsin₂ t ht]
    rintro ⟨hs, hs'⟩
    have hπ := (Real.sin_nonneg_iff_of_nonneg_of_lt_two_pi (by linarith [hta.1])
      (by linarith [hta.2])).mp hs
    exact ⟨t, ht, hta.1, le_of_not_gt fun h ↦
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hab.1])).not_ge hs'⟩
  · rintro ⟨s, hs, has, hsb⟩
    rw [← hsin₁ s hs, ← hsin₂ s hs]
    constructor <;> apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith [hab.2]

/-- A pointed arc of length less than half a turn contains a direction
strictly after its start and up to its end exactly when the corresponding
two determinants are positive and nonnegative. -/
theorem det₂_pos_nonneg_iff_mem_angleIoc {x y v : Fin 2 → ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hv : v ≠ 0) {b : ℝ}
    (hb : b = polarAngle y ∨ b = polarAngle y + 2 * Real.pi)
    (hab : 0 < b - polarAngle x ∧ b - polarAngle x < Real.pi) :
    0 < det₂ x v ∧ 0 ≤ det₂ v y ↔
      ∃ t : ℝ, (t = polarAngle v ∨ t = polarAngle v + 2 * Real.pi) ∧
        polarAngle x < t ∧ t ≤ b := by
  have he := det₂_nonneg_iff_mem_angleInterval hx hy hv rfl hb hab
  have hs (t) (ht : t = polarAngle v ∨ t = polarAngle v + 2 * Real.pi) :
      Real.sin (t - polarAngle x) = Real.sin (polarAngle v - polarAngle x) := by
    rcases ht with rfl | rfl <;> simp [add_sub_right_comm, Real.sin_add_two_pi]
  constructor
  · rintro ⟨hl, hr⟩
    obtain ⟨t, ht, hxt, hty⟩ := he.mp ⟨hl.le, hr⟩
    refine ⟨t, ht, hxt.lt_of_ne ?_, hty⟩
    intro heq
    rw [det₂_eq_sin, ← hs t ht, ← heq, sub_self, Real.sin_zero, mul_zero] at hl
    exact hl.false
  · rintro ⟨t, ht, hxt, hty⟩
    refine ⟨?_, (he.mpr ⟨t, ht, hxt.le, hty⟩).2⟩
    rw [det₂_eq_sin, ← hs t ht]
    exact mul_pos (mul_pos (norm_toLp_pos hx) (norm_toLp_pos hv))
      (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxt) (by linarith [hab.2]))

/-- Reflecting the second coordinate reverses a nonzero direction on the circle.
The positive first axis stays at angle zero. -/
theorem polarAngle_reflection {x y : Fin 2 → ℝ} (hx : x ≠ 0)
    (h₀ : y 0 = x 0) (h₁ : y 1 = -x 1) :
    polarAngle y = if polarAngle x = 0 then 0 else 2 * Real.pi - polarAngle x := by
  have hn : ‖WithLp.toLp 2 y‖ = ‖WithLp.toLp 2 x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two, h₀, h₁]
  have hp : ‖WithLp.toLp 2 x‖ ≠ 0 := norm_ne_zero_iff.mpr (mt (WithLp.toLp_eq_zero 2).mp hx)
  have he : Real.cos (polarAngle y) = Real.cos (polarAngle x) := by
    apply mul_left_cancel₀ hp
    rw [← hn, norm_mul_cos_polarAngle, hn, norm_mul_cos_polarAngle, h₀]
  obtain ⟨hl, hu⟩ := polarAngle_bounds x
  obtain ⟨hl', hu'⟩ := polarAngle_bounds y
  rcases lt_trichotomy (x 1) 0 with h | h | h
  · have hπ := lt_of_not_ge (mt (polarAngle_le_pi_iff x).mp h.not_ge)
    have hπ' := (polarAngle_le_pi_iff y).mpr (by rw [h₁]; linarith)
    rw [ite_eq_right (by linarith [Real.pi_pos])]
    exact Real.injOn_cos ⟨hl', hπ'⟩ ⟨by linarith, by linarith⟩
      (by rw [Real.cos_two_pi_sub, he])
  · obtain rfl : x = y := by ext j; fin_cases j <;> simp [h₀, h₁, h]
    have hπ := (polarAngle_le_pi_iff x).mpr h.ge
    split
    · assumption
    · have hsin := (mul_eq_zero.mp ((norm_mul_sin_polarAngle x).trans h)).resolve_left hp
      have hpi : polarAngle x = Real.pi := hπ.eq_of_not_lt fun hh ↦
        (Real.sin_pos_of_pos_of_lt_pi (hl.lt_of_ne (by grind)) hh).ne' hsin
      linarith
  · have hπ := (polarAngle_le_pi_iff x).mpr h.le
    have hπ' := lt_of_not_ge (mt (polarAngle_le_pi_iff y).mp (by rw [h₁]; linarith))
    rw [ite_eq_right (by
      intro hx₀
      have hh := norm_mul_sin_polarAngle x
      rw [hx₀, Real.sin_zero, mul_zero] at hh
      exact h.ne hh)]
    have hh : 2 * Real.pi - polarAngle y = polarAngle x :=
      Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨hl, hπ⟩ (by rw [Real.cos_two_pi_sub, he])
    linarith

end QPainleve
