/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.ChargeNorm
public import QPainleve.Analysis.SpecialFunctions.Trigonometric.PolarAngle
import TauCeti.LinearAlgebra.IntegralLattice.OrderedForm

/-!
# The oriented relation norm of a charge family

The chosen lattice basis fixes the orientation. The polar angle gives a canonical
positive cut before a fan is chosen, with repeated labels at the same position.
-/

public noncomputable section

namespace QPainleve.Toric

variable {N ι : Type*} [AddCommGroup N] (b : Module.Basis (Fin 2) ℤ N)

local notation "coord" x => (Int.castRingHom ℝ) ∘ b.equivFun x

/-- Polar angle in an oriented integral basis. -/
def chargeAngle (x : N) : ℝ := polarAngle (coord x)

/-- Real coordinates used to take the polar angle. -/
theorem chargeAngle_def (x : N) : chargeAngle b x = polarAngle (coord x) := (rfl)

/-- Ties of charge angles have determinant zero, including zero vectors. -/
theorem detDualEquiv_eq_zero_of_chargeAngle_eq {x y : N} (h : chargeAngle b x = chargeAngle b y) :
    b.detDualEquiv x y = 0 := by
  have he := det₂_eq_sin (coord x) (coord y)
  rw [← chargeAngle_def, ← chargeAngle_def, h, sub_self, Real.sin_zero, mul_zero,
    b.detDualEquiv_map_equivFun, Int.coe_castRingHom] at he
  exact_mod_cast he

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
  have hy := (polarAngle_bounds ((Int.castRingHom ℝ) ∘ c.equivFun y)).1
  change 0 ≤ chargeAngle c y at hy
  have hx' : 0 ≤ chargeAngle c x := (polarAngle_bounds _).1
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

/-- Replacing the integral basis by a basis of the same orientation changes
only the cut of the charge angles. The norm on relations is unchanged. -/
theorem relationNorm_eq_of_det_eq_one (c : Module.Basis (Fin 2) ℤ N) (hc : b.det c = 1) :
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

/-- In a rank-two charge family nonzero modulo two, every relation has even norm.
Refining the polar order at a tie leaves the determinant pairing unchanged. -/
theorem even_relationNorm (hv : ∀ i, ¬ ∃ w, 2 • w = v i)
    (x : (Fintype.linearCombination ℤ v).ker) : Even (relationNorm b v x) := by
  let f (i : ι) := toLex (chargeAngle b (v i), Fintype.equivFin ι i)
  have hi : Function.Injective f :=
    fun _ _ he ↦ (Fintype.equivFin ι).injective (congrArg (fun z ↦ (ofLex z).2) he)
  let := LinearOrder.lift' f hi
  have hp (i j : ι) (h : b.detDualEquiv (v i) (v j) ≠ 0) :
      chargeAngle b (v i) < chargeAngle b (v j) ↔ i < j := by
    change _ ↔ f i < f j
    rw [Prod.Lex.lt_iff]
    simp [f, mt (detDualEquiv_eq_zero_of_chargeAngle_eq b) h]
  rw [relationNorm_apply, chargeNorm_eq_orderedForm b v (chargeAngle b ∘ v) hp]
  exact LinearMap.BilinForm.even_orderedForm_self_of_mem_ker (-b.detDualEquiv.toLinearMap)
    (fun z ↦ by simp [b.detDualEquiv_self]) b
    (by simp [b.detDualEquiv_apply_basis_zero_one]) hv x.property

end QPainleve.Toric
