/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.RelationNorm

/-!
# Unimodular transport of relations

Changing orientation negates every determinant and reverses the angular order.
The first ray stays at zero under reflection in the first axis, forcing a change
of cut as well. A rotation on the charge kernel removes the resulting correction.
-/

public noncomputable section

namespace QPainleve.Toric

variable {N ι : Type*} [AddCommGroup N] (b : Module.Basis (Fin 2) ℤ N)
  [Fintype ι] (v : ι → N)

private theorem relationNorm_reflect :
    relationNorm (b.unitsSMul ![(1 : ℤˣ), -1]) v = relationNorm b v := by
  let c := b.unitsSMul ![(1 : ℤˣ), -1]
  have hd (x y : N) : c.detDualEquiv x y = -b.detDualEquiv x y := by
    simp [c, Module.Basis.detDualEquiv_apply, Module.Basis.det_unitsSMul, Fin.prod_univ_two]
  have hp (x : N) (hx : x ≠ 0) : chargeAngle c x =
      if chargeAngle b x = 0 then 0 else 2 * Real.pi - chargeAngle b x := by
    have hc : x = c.equivFun x 0 • b 0 - c.equivFun x 1 • b 1 := by
      simpa only [Fin.sum_univ_two, c, Module.Basis.unitsSMul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Units.smul_def, Units.val_one, Units.val_neg, one_smul,
        neg_smul, smul_neg, sub_eq_add_neg] using (c.sum_equivFun x).symm
    rw [chargeAngle_def, chargeAngle_def]
    refine polarAngle_reflection ?_ ?_ ?_
    · intro he
      exact hx (b.equivFun.injective (by ext j; simpa using congrFun he j))
    · have h := congrArg (fun z ↦ b.equivFun z 0) hc
      simpa [Function.comp_apply] using (congrArg (Int.castRingHom ℝ) h.symm)
    · have h := congrArg (fun z ↦ b.equivFun z 1) hc
      simpa [Function.comp_apply] using (congrArg (fun z : ℤ ↦ -(z : ℝ)) h.symm)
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
  have hl (k) : 0 ≤ chargeAngle b (v k) ∧ chargeAngle b (v k) < 2 * Real.pi := by
    rw [chargeAngle_def]
    exact polarAngle_bounds _
  simp only [Function.comp_apply, hp _ hi, hp _ hj, p]
  have hi' := hl i
  have hj' := hl j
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

variable {N' : Type*} [AddCommGroup N']

/-- Unimodular transport of all charges identifies the relation lattices
isometrically. In particular reflecting the rays as in duality for toric difference
connections preserves the index with the original multiplicity labels. -/
def relationNormEquiv (e : N ≃ₗ[ℤ] N') (c : Module.Basis (Fin 2) ℤ N') :
    (relationNorm b v).IsometryEquiv (relationNorm c (e ∘ v)) where
  toLinearEquiv := LinearEquiv.ofEq _ _ (by
    have hh : Fintype.linearCombination ℤ (e ∘ v) =
        e.toLinearMap.comp (Fintype.linearCombination ℤ v) := by
      ext x
      simp only [Fintype.linearCombination_apply, LinearMap.comp_apply, Function.comp_apply,
        LinearEquiv.coe_toLinearMap, map_sum, map_smul]
    rw [hh, e.ker_comp])
  map_app' x := by
    rw [relationNorm_eq (b.map e) _ c, relationNorm_apply, relationNorm_apply]
    have ha (z : N) : chargeAngle (b.map e) (e z) = chargeAngle b z := by
      rw [chargeAngle_def, chargeAngle_def, Module.Basis.map_equivFun]
      simp
    simp only [chargeNorm_apply, Function.comp_apply, ha, Module.Basis.detDualEquiv_map]
    rfl

@[simp] theorem relationNormEquiv_apply (e : N ≃ₗ[ℤ] N') (c : Module.Basis (Fin 2) ℤ N')
    (x : (Fintype.linearCombination ℤ v).ker) : (relationNormEquiv b v e c x).val = x.val := by
  rfl

@[simp] theorem relationNormEquiv_symm_apply (e : N ≃ₗ[ℤ] N') (c : Module.Basis (Fin 2) ℤ N')
    (x : (Fintype.linearCombination ℤ (e ∘ v)).ker) :
    ((relationNormEquiv b v e c).symm x).val = x.val := by
  rfl

end QPainleve.Toric
