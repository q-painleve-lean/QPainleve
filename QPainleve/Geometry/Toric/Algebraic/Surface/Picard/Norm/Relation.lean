/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.Norm.Formula
public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Fan
public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Intersection
public import QPainleve.Geometry.Toric.Algebraic.Surface.Subdivision.Projective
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
  (b : Module.Basis (Fin 2) ℤ N) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
  (s : ι → Φ.Ray)

local notation "X" => (Φ.finiteFanScheme K)
local notation "B" => intersectionBilinForm K X
local notation "Q" => BilinForm.prod B (-(dotProductBilin ℤ ℤ : BilinForm ℤ (ι → ℤ)))

local notation "a" => (Ray.primitiveGenerator (Phi := Φ) ∘ s)
local notation "W" => LinearMap.ker (Fintype.linearCombination ℤ a)

local notation "O" => BilinForm.orthogonal Q (LinearMap.range (markedBoundaryMap K hΦ s))
local notation "f" => boundaryOrthogonalToRelation K hΦ s B

/-- Mutual intersection of any two boundary-orthogonal classes depends only on the
charge relations given by their negative exceptional coordinates. -/
theorem boundaryOrthogonal_intersection :
    letI := hc.nonempty_cones
    letI := Φ.isProjectiveOver_finiteFanScheme_of_isComplete K hΦ hc b
    let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (CommRingCat.of K)) := by
      rw [Φ.finiteFanScheme_over K]
      have hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
      exact hN ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec K
    (Q).restrict O = (relationIntersectionForm b a).compl₁₂ f f := by
  let := hc.nonempty_cones
  let := Φ.isProjectiveOver_finiteFanScheme_of_isComplete K hΦ hc b
  intro _
  apply eq_relationIntersectionForm_comp _ _
    ((isSymm_intersectionBilinForm_prod_neg_dotProductBilin K X).compl₁₂ (O).subtype)
  intro z
  change (Q) z.val z.val = _
  obtain ⟨n, hn, u, hu⟩ := exists_cyclicRayNumbering b hΦ hc
  rw [relationNorm_eq_of_cyclicRayNumbering b hΦ u hu s, orderedRelationNorm_apply,
    chargeNorm_reverse, neg_add]
  simpa only [boundaryOrthogonalToRelation_apply,
    Function.comp_apply, Pi.neg_apply, neg_sq, mul_neg, neg_mul, neg_neg, sub_eq_add_neg] using
      boundary_orthogonal_norm_eq_sum_det K b hΦ hc u hu s z

/-- The lift from integral charge relations to the boundary orthogonal complement
preserves the full pairing for every smooth complete fan carrying the charges. -/
theorem boundaryOrthogonalEquivChargeKernel_symm_intersection :
    letI := hc.nonempty_cones
    letI := Φ.isProjectiveOver_finiteFanScheme_of_isComplete K hΦ hc b
    let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (CommRingCat.of K)) := by
      rw [Φ.finiteFanScheme_over K]
      have hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
      exact hN ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec K
    ∀ [LinearMap.IsPerfPair Q],
      let e := (boundaryOrthogonalEquivChargeKernel K hΦ s Q).trans (rayChargeKernelEquiv s)
      BilinForm.congr e ((Q).restrict O) = relationIntersectionForm b a := by
  let := hc.nonempty_cones
  let := Φ.isProjectiveOver_finiteFanScheme_of_isComplete K hΦ hc b
  intro _ _ e
  ext x y
  rw [BilinForm.congr_apply, boundaryOrthogonal_intersection K b hΦ hc s]
  change relationIntersectionForm b a (f (e.symm x)) (f (e.symm y)) = _
  have h (z : W) : f (e.symm z) = z := by
    apply Subtype.ext
    simp [e]
  rw [h, h]

end TauCeti.Toric.Fan
