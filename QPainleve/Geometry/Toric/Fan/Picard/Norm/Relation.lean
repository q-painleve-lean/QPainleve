/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.RelationNorm
public import QPainleve.Geometry.Toric.Fan.Picard.Norm.Formula

import QPainleve.Geometry.Toric.BaseChange.Fan.Basic

/-!
# The relation form in marked Picard coordinates

Under the boundary-orthogonal charge comparison the intersection square
is the negative of the positive-order relation norm.
-/

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.Chow
open LinearMap (BilinForm)
open QPainleve.Toric

namespace TauCeti.Toric.Fan

universe u

variable {N : Type u} {V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Fintype ι]

/-- Express the fan charge map as the linear combination of the chosen generators. -/
theorem rayChargeMap_eq_linearCombination (s : ι → Φ.Ray) :
    rayChargeMap s = Fintype.linearCombination ℤ (Ray.primitiveGenerator (Phi := Φ) ∘ s) := by
  classical
  ext j
  simp

variable (K : Type u) [Field K]
  [Nonempty Φ.cones] [(Φ.finiteFanScheme K).IsProjectiveOver K]
  (b : Module.Basis (Fin 2) ℤ N) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
  {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
  (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
    ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
  (s : ι → Φ.Ray)

local notation "X" => (Φ.finiteFanScheme K)
local notation "B" => intersectionBilinForm K X
local notation "Q" => BilinForm.prod B (-(dotProductBilin ℤ ℤ : BilinForm ℤ (ι → ℤ)))

include hc hu in
/-- Each relation has norm equal to minus the self-intersection of its
boundary-orthogonal lift in any compatible smooth complete fan marking. -/
theorem boundaryOrthogonalEquivChargeKernel_symm_norm :
    let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (CommRingCat.of K)) := by
      rw [Φ.finiteFanScheme_over K]
      have hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
      exact hN ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec K
    ∀ [LinearMap.IsPerfPair Q] (x : (rayChargeMap s).ker),
      let y := (boundaryOrthogonalEquivChargeKernel K hΦ s Q).symm x
      (Q) y.val y.val = -relationNorm b (Ray.primitiveGenerator (Phi := Φ) ∘ s)
        ⟨x.val, by rw [← rayChargeMap_eq_linearCombination]; exact x.property⟩ := by
  intro _ _ x
  rw [relationNorm_eq_of_cyclicRayNumbering b hΦ u hu s, orderedRelationNorm_apply,
    chargeNorm_reverse, neg_add]
  simpa only [Function.comp_apply, boundaryOrthogonalEquivChargeKernel_symm_snd,
    Pi.neg_apply, neg_sq, mul_neg,
    neg_mul, neg_neg, sub_eq_add_neg] using boundary_orthogonal_norm_eq_sum_det K b hΦ hc u hu s
      ((boundaryOrthogonalEquivChargeKernel K hΦ s Q).symm x)

end TauCeti.Toric.Fan
