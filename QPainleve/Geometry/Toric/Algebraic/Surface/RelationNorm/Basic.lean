/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.ChargeNorm
public import QPainleve.Analysis.SpecialFunctions.Trigonometric.PolarAngle
/-!
# Basis independence of the toric relation form

The chosen lattice basis fixes the orientation. The polar angle gives a canonical
positive cut before a fan is chosen, with repeated labels at the same position.
Reflecting the basis reverses both the angle order and determinant signs.
The resulting form on relations is independent of the chosen basis.
-/

public noncomputable section

namespace QPainleve.Toric

variable {N ι : Type*} [AddCommGroup N] (b : Module.Basis (Fin 2) ℤ N)

local notation "coord" x => (Int.castRingHom ℝ) ∘ b.equivFun x

/-- Polar angle in an oriented integral basis. -/
def chargeAngle (x : N) : ℝ := polarAngle (coord x)

/-- Real coordinates used to take the polar angle. -/
theorem chargeAngle_def (x : N) : chargeAngle b x = polarAngle (coord x) := (rfl)

/-- Charge angles are unchanged when both basis and charge are transported. -/
@[simp] theorem chargeAngle_map {N' : Type*} [AddCommGroup N'] (e : N ≃ₗ[ℤ] N') (x : N) :
    chargeAngle (b.map e) (e x) = chargeAngle b x := by
  rw [chargeAngle_def, chargeAngle_def, Module.Basis.map_equivFun]
  simp

/-- Charge angles lie in the half-open interval from zero to one full turn. -/
theorem chargeAngle_bounds (x : N) :
    0 ≤ chargeAngle b x ∧ chargeAngle b x < 2 * Real.pi :=
  polarAngle_bounds _

/-- The polar angle belongs to the closed first half-turn precisely for
a nonnegative second coordinate. -/
@[simp]
theorem chargeAngle_le_pi_iff (z : N) : chargeAngle b z ≤ Real.pi ↔ 0 ≤ b.equivFun z 1 := by
  rw [chargeAngle_def, polarAngle_le_pi_iff]
  simp

/-- Ties of charge angles have determinant zero, including zero vectors. -/
theorem detDualEquiv_eq_zero_of_chargeAngle_eq {x y : N} (h : chargeAngle b x = chargeAngle b y) :
    b.detDualEquiv x y = 0 := by
  have he := det₂_eq_sin (coord x) (coord y)
  rw [← chargeAngle_def, ← chargeAngle_def, h, sub_self, Real.sin_zero, mul_zero,
    b.detDualEquiv_map_equivFun, Int.coe_castRingHom] at he
  exact_mod_cast he

/-- Within either half-turn, the angular order gives the nonnegative
determinant orientation. Both horizontal axes lie in the closed upper half. -/
theorem detDualEquiv_nonneg_of_chargeAngle_le {x y : N}
    (hs : 0 ≤ b.equivFun x 1 ↔ 0 ≤ b.equivFun y 1)
    (h : chargeAngle b x ≤ chargeAngle b y) : 0 ≤ b.detDualEquiv x y := by
  have hd : 0 ≤ (Pi.basisFun ℝ (Fin 2)).detDualEquiv (coord x) (coord y) :=
    det₂_nonneg_of_polarAngle_le (by simpa using hs) h
  rw [b.detDualEquiv_map_equivFun, Int.coe_castRingHom] at hd
  exact_mod_cast hd

/-- The first basis vector gives the starting angle. -/
@[simp] theorem chargeAngle_basis_zero : chargeAngle b (b 0) = 0 := by
  rw [chargeAngle_def, ← polarAngle_single_zero_one]
  congr 1
  ext j
  simp [Pi.single_apply, Finsupp.single_apply]

private theorem coord_ne_zero {x : N} (h : x ≠ 0) : (coord x) ≠ 0 := by
  intro he
  apply h
  apply b.equivFun.injective
  ext j
  have hj := congrFun he j
  simpa using hj

/-- The oriented half-open angular interval from `x` to `y`, allowing a wrap across
the positive axis, is cut out by two determinant inequalities. -/
theorem mem_arc_iff {x y z : N} (h : 0 < b.detDualEquiv x y) (hz : z ≠ 0) :
    0 < b.detDualEquiv x z ∧ 0 ≤ b.detDualEquiv z y ↔
      if chargeAngle b y < chargeAngle b x then
        chargeAngle b x < chargeAngle b z ∨ chargeAngle b z ≤ chargeAngle b y
      else chargeAngle b x < chargeAngle b z ∧ chargeAngle b z ≤ chargeAngle b y := by
  have hd : 0 < (Pi.basisFun ℝ (Fin 2)).detDualEquiv (coord x) (coord y) := by
    rw [b.detDualEquiv_map_equivFun, Int.coe_castRingHom]
    exact_mod_cast h
  have hx : (coord x) ≠ 0 := fun he ↦ by
    rw [he, map_zero, LinearMap.zero_apply] at hd
    exact hd.false
  have hy : (coord y) ≠ 0 := fun he ↦ by
    rw [he, map_zero] at hd
    exact hd.false
  have hv := coord_ne_zero b hz
  have hstep := polarAngle_step hd
  have hu := polarAngle_bounds (coord x)
  have ht := polarAngle_bounds (coord y)
  have ha := polarAngle_bounds (coord z)
  have he : 0 < b.detDualEquiv x z ∧ 0 ≤ b.detDualEquiv z y ↔
      0 < (Pi.basisFun ℝ (Fin 2)).detDualEquiv (coord x) (coord z) ∧
        0 ≤ (Pi.basisFun ℝ (Fin 2)).detDualEquiv (coord z) (coord y) := by
    rw [b.detDualEquiv_map_equivFun, b.detDualEquiv_map_equivFun, Int.coe_castRingHom]
    norm_cast
  rw [he]
  simp only [chargeAngle_def]
  split at hstep
  · rw [ite_eq_left (show polarAngle (coord y) < polarAngle (coord x) by linarith [hstep.2]),
      det₂_pos_nonneg_iff_mem_angleIoc hx hy hv (.inr rfl) hstep]
    constructor
    · rintro ⟨t, rfl | rfl, h₁, h₂⟩
      · exact .inl h₁
      · exact .inr (by linarith)
    · rintro (h₁ | h₂)
      · exact ⟨_, .inl rfl, h₁, by linarith [ha.2, ht.1]⟩
      · exact ⟨_, .inr rfl, by linarith [ha.1, hu.2], by linarith⟩
  · rw [ite_eq_right (not_lt.mpr (sub_pos.mp hstep.1).le),
      det₂_pos_nonneg_iff_mem_angleIoc hx hy hv (.inl rfl) hstep]
    refine ⟨?_, fun hh ↦ ⟨_, .inl rfl, hh⟩⟩
    rintro ⟨t, rfl | rfl, h₁, h₂⟩
    · exact ⟨h₁, h₂⟩
    · linarith [ha.1, ht.2]

private theorem chargeAngle_lt_iff_of_pos_det (c : Module.Basis (Fin 2) ℤ N)
    (hc : ∀ x y, c.detDualEquiv x y = b.detDualEquiv x y)
    {x y : N} (hxy : 0 < b.detDualEquiv x y) :
    chargeAngle c y < chargeAngle c x ↔
      if chargeAngle b y < chargeAngle b x then
        chargeAngle b x < chargeAngle b (c 0) ∨ chargeAngle b (c 0) ≤ chargeAngle b y
      else chargeAngle b x < chargeAngle b (c 0) ∧ chargeAngle b (c 0) ≤ chargeAngle b y := by
  have hz : c 0 ≠ 0 := c.ne_zero _
  rw [← mem_arc_iff b hxy hz, ← hc x, ← hc (c 0),
    mem_arc_iff c (by rwa [hc]) hz, chargeAngle_basis_zero]
  have hy := (chargeAngle_bounds c y).1
  have hx' := (chargeAngle_bounds c x).1
  split <;> grind
variable [Fintype ι] (v : ι → N)

/-- The norm on the charge kernel, with positive angular order determined by the basis. -/
def relationNorm : QuadraticForm ℤ (Fintype.linearCombination ℤ v).ker :=
  orderedRelationNorm b v (chargeAngle b ∘ v)

/-- The intrinsic relation form is the restriction in positive angular order. -/
theorem relationNorm_def :
    relationNorm b v = orderedRelationNorm b v (chargeAngle b ∘ v) := (rfl)

/-- Evaluate the relation norm using the angular positions of the charges. -/
@[simp] theorem relationNorm_apply (x : (Fintype.linearCombination ℤ v).ker) :
    relationNorm b v x = chargeNorm b v (chargeAngle b ∘ v) x.val :=
  orderedRelationNorm_apply b v _ x

private theorem relationNorm_eq_of_det_eq_one (c : Module.Basis (Fin 2) ℤ N) (hc : b.det c = 1) :
    relationNorm c v = relationNorm b v := by
  have hd (x y : N) : c.detDualEquiv x y = b.detDualEquiv x y := by
    have hh := b.det.eq_smul_basis_det c
    rw [hc, one_smul] at hh
    rw [Module.Basis.detDualEquiv_apply, Module.Basis.detDualEquiv_apply, hh]
  have he : orderedRelationNorm c v (chargeAngle c ∘ v) =
      orderedRelationNorm b v (chargeAngle c ∘ v) := by
    ext x
    simp only [orderedRelationNorm_apply, chargeNorm_apply, hd]
  rw [relationNorm_def, relationNorm_def, he]
  apply orderedRelationNorm_rotate _ _ _ _ (chargeAngle b (c 0))
  intro i j hij
  simp only [Function.comp_apply]
  have hne : chargeAngle b (v i) ≠ chargeAngle b (v j) :=
    mt (detDualEquiv_eq_zero_of_chargeAngle_eq b) hij
  have hne' : chargeAngle c (v i) ≠ chargeAngle c (v j) :=
    mt (detDualEquiv_eq_zero_of_chargeAngle_eq c) (by rwa [hd])
  rcases lt_or_gt_of_ne hij with h | h
  · have hh := chargeAngle_lt_iff_of_pos_det b c hd (x := v j) (y := v i)
      (by rw [b.detDualEquiv_swap]; exact neg_pos.mpr h)
    split_ifs at * <;> grind
  · have hh := chargeAngle_lt_iff_of_pos_det b c hd h
    split_ifs at * <;> grind

private theorem relationNorm_reflect :
    relationNorm (b.unitsSMul ![(1 : ℤˣ), -1]) v = relationNorm b v := by
  let c := b.unitsSMul ![(1 : ℤˣ), -1]
  have hd (x y : N) : c.detDualEquiv x y = -b.detDualEquiv x y := by
    simp [c, Module.Basis.detDualEquiv_apply, Module.Basis.det_unitsSMul, Fin.prod_univ_two]
  have hp (x : N) (hx : x ≠ 0) : chargeAngle c x =
      if chargeAngle b x = 0 then 0 else 2 * Real.pi - chargeAngle b x := by
    rw [chargeAngle_def, chargeAngle_def]
    refine polarAngle_reflection (coord_ne_zero b hx) ?_ ?_ <;>
      simp [c, Module.Basis.equivFun_apply, Module.Basis.repr_unitsSMul, Units.smul_def]
  -- Negated angles reverse the order. The ray at zero is now last.
  let p (i : ι) := -chargeAngle b (v i)
  have he : orderedRelationNorm c v p = orderedRelationNorm b v (chargeAngle b ∘ v) := by
    ext x
    rw [orderedRelationNorm_apply, orderedRelationNorm_apply, chargeNorm_apply, chargeNorm_reverse]
    simp only [p, neg_lt_neg_iff, hd, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add,
      Function.comp_apply]
  rw [relationNorm_def, relationNorm_def, ← he]
  change orderedRelationNorm c v (chargeAngle c ∘ v) = _
  -- Move the cut past zero to put that ray first again.
  apply orderedRelationNorm_rotate _ _ _ _ 0
  intro i j hij
  have hi : v i ≠ 0 := by
    intro h
    rw [h, map_zero, LinearMap.zero_apply] at hij
    exact hij rfl
  have hj : v j ≠ 0 := by
    intro h
    rw [h, map_zero] at hij
    exact hij rfl
  simp only [Function.comp_apply, hp _ hi, hp _ hj, p]
  have hi' := chargeAngle_bounds b (v i)
  have hj' := chargeAngle_bounds b (v j)
  split_ifs <;> grind

/-- The norm on relations is independent of the entire integral basis,
including its orientation. Reversing the orientation reverses the angular
order and negates the determinant. -/
theorem relationNorm_eq (c : Module.Basis (Fin 2) ℤ N) :
    relationNorm c v = relationNorm b v := by
  rcases Int.isUnit_iff.mp (b.isUnit_det c) with hc | hc
  · exact relationNorm_eq_of_det_eq_one b v c hc
  · rw [← relationNorm_reflect b v]
    apply relationNorm_eq_of_det_eq_one
    simp [Module.Basis.det_unitsSMul, Fin.prod_univ_two, hc]

/-- In a rank-two charge family nonzero modulo two, every relation has even norm.
Refining the polar order at a tie leaves the determinant pairing unchanged. -/
theorem even_relationNorm (hv : ∀ i, ¬ ∃ w, 2 • w = v i)
    (x : (Fintype.linearCombination ℤ v).ker) : Even (relationNorm b v x) := by
  exact even_orderedRelationNorm b v (chargeAngle b ∘ v) hv
    (fun _ _ ↦ detDualEquiv_eq_zero_of_chargeAngle_eq b) x

end QPainleve.Toric
