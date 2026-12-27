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

local notation "O" => BilinForm.orthogonal Q (LinearMap.range (markedBoundaryMap K hΦ s))
local notation "rel(" z ")" => rayChargeKernelEquiv s
  (Subtype.mk (-Prod.snd (Subtype.val z)) (markedBoundary_orthogonal_neg_snd_mem_ker K hΦ s B z))

include hc in
/-- Mutual intersection of any two boundary-orthogonal classes depends only on the
charge relations given by their negative exceptional coordinates. -/
theorem boundaryOrthogonal_intersection :
    let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (CommRingCat.of K)) := by
      rw [Φ.finiteFanScheme_over K]
      have hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
      exact hN ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec K
    ∀ x y : O, (Q) x.val y.val = relationIntersectionForm b a rel(x) rel(y) := by
  intro _ x y
  let f : (O) →ₗ[ℤ] W := (rayChargeKernelEquiv s).toLinearMap.comp
    (((-LinearMap.snd ℤ _ _).comp (O).subtype).codRestrict (rayChargeMap s).ker
      (markedBoundary_orthogonal_neg_snd_mem_ker K hΦ s B))
  suffices (Q).restrict O = (relationIntersectionForm b a).compl₁₂ f f from
    LinearMap.congr_fun₂ this x y
  apply eq_relationIntersectionForm_comp _ _
    ((isSymm_intersectionBilinForm_prod_neg_dotProductBilin K X).compl₁₂ (O).subtype)
  intro z
  change (Q) z.val z.val = _
  obtain ⟨n, hn, u, hu⟩ := exists_cyclicRayNumbering b hΦ hc
  rw [relationNorm_eq_of_cyclicRayNumbering b hΦ u hu s, orderedRelationNorm_apply,
    chargeNorm_reverse, neg_add]
  simpa only [show (f z).val = -z.val.2 from rayChargeKernelEquiv_apply s _,
    Function.comp_apply, Pi.neg_apply, neg_sq, mul_neg, neg_mul, neg_neg, sub_eq_add_neg] using
      boundary_orthogonal_norm_eq_sum_det K b hΦ hc u hu s z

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
  have h (z : W) : rel(lift z) = z := by
    apply Subtype.ext
    simp [lift]
  rw [boundaryOrthogonal_intersection K b hΦ hc s (lift x) (lift y), h, h]

end TauCeti.Toric.Fan
