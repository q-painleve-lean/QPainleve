/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.RelationNorm.Intersection
public import QPainleve.Geometry.Toric.Fan.RelationNorm
public import QPainleve.Geometry.Toric.Fan.Picard.Norm.Formula
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# The relation form in marked Picard coordinates

Under the boundary-orthogonal charge comparison the marked Picard pairing
is the integral intersection form on relations of the labeled primitive generators.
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

variable (K : Type u) [Field K]
  [Nonempty Φ.cones] [(Φ.finiteFanScheme K).IsProjectiveOver K]
  (b : Module.Basis (Fin 2) ℤ N) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
  (s : ι → Φ.Ray)

local notation "X" => (Φ.finiteFanScheme K)
local notation "B" => intersectionBilinForm K X
local notation "Q" => BilinForm.prod B (-(dotProductBilin ℤ ℤ : BilinForm ℤ (ι → ℤ)))

local notation "a" => (Ray.primitiveGenerator (Phi := Φ) ∘ s)
local notation "W" => LinearMap.ker (Fintype.linearCombination ℤ a)

include hc in
/-- The lift from integral charge relations to the boundary orthogonal complement
preserves the full pairing for every smooth complete fan carrying the charges. -/
theorem boundaryOrthogonalEquivChargeKernel_symm_intersection :
    let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (CommRingCat.of K)) := by
      rw [Φ.finiteFanScheme_over K]
      have hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
      exact hN ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec K
    ∀ [LinearMap.IsPerfPair Q] (x y : W),
      let lift := (rayChargeKernelEquiv s).symm.trans
        (boundaryOrthogonalEquivChargeKernel K hΦ s Q).symm
      (Q) (lift x).val (lift y).val = relationIntersectionForm b a x y := by
  intro _ _ x y lift
  let f := (Submodule.subtype _).comp lift.toLinearMap
  suffices (Q).compl₁₂ f f = relationIntersectionForm b a from
    LinearMap.congr_fun₂ this x y
  apply eq_relationIntersectionForm
  · have hs : (Q).IsSymm := BilinForm.isSymm_prod_iff.mpr
      ⟨isSymm_intersectionBilinForm K X, ⟨fun z w ↦ congrArg Neg.neg
        (isSymm_dotProductBilin.eq z w)⟩⟩
    exact hs.compl₁₂ f
  intro z
  change (Q) (lift z).val (lift z).val = _
  obtain ⟨n, hn, u, hu⟩ := exists_cyclicRayNumbering b hΦ hc
  rw [relationNorm_eq_of_cyclicRayNumbering b hΦ u hu s, orderedRelationNorm_apply,
    chargeNorm_reverse, neg_add]
  simpa only [lift, LinearEquiv.trans_apply, rayChargeKernelEquiv_symm_apply,
    Function.comp_apply, boundaryOrthogonalEquivChargeKernel_symm_snd,
    Pi.neg_apply, neg_sq, mul_neg, neg_mul, neg_neg, sub_eq_add_neg] using
      boundary_orthogonal_norm_eq_sum_det K b hΦ hc u hu s (lift z)

end TauCeti.Toric.Fan
