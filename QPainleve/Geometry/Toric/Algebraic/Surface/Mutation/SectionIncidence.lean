/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Fin.Embedding
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Centres.Basic
public import QPainleve.AlgebraicGeometry.Blowup.Tower.StrictTransform.Incidence
public import QPainleve.Geometry.Toric.Algebraic.Surface.Mutation.Blowup.Basic

import QPainleve.Geometry.Toric.Algebraic.BaseChange.Boundary.RayDivisor
import QPainleve.AlgebraicGeometry.Blowup.Tower.StrictTransform.BaseMultiplicity
import QPainleve.AlgebraicGeometry.Blowup.Tower.StrictTransform.Reorder
import QPainleve.AlgebraicGeometry.Blowup.Tower.StrictTransform.Transport
import QPainleve.AlgebraicGeometry.Scheme.LocalDimension
import QPainleve.Geometry.Toric.Algebraic.Surface.Mutation.Boundary
import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Basic

/-!
# Transport of centers incident to a ray divisor through a mutation

In a resolved elementary link the two initial blowups share an isomorphic
model. The strict transform of a ray divisor corresponds to the strict transform
of the ray carried by the mutation. If the original pivot is moved to the front,
the retained centers on those successive strict transforms are identified in
their original relative order, even above the pivot itself.
-/

public section

open AlgebraicGeometry CategoryTheory Module PointedCone
open QPainleve TauCeti.AlgebraicGeometry.BlowupTower TauCeti.AlgebraicGeometry LineBundleClass
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

variable (K : Type) [Field K] [PerfectField K]

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {Φ : Fan i} (ρ : Φ.Ray) (b : Basis (Fin 2) ℤ N)
  (hOpp : hull ℝ {i (-ρ.primitiveGenerator)} ∈ Φ.cones) (c : Kˣ)
  (hΦ : Φ.IsRegular) (u : Φ.Ray)

local notation "hv" => Ray.primitiveGenerator_ne_zero ρ
local notation "hp" => Ray.hull_primitiveGenerator_mem ρ
local notation "Ψ" => Φ.mutationFan b hv hp hOpp
local notation "hΨ" => Iff.mpr (Φ.isRegular_mutationFan_iff b hv hp hOpp) hΦ
local notation "r" => Φ.mutationFanRayEquiv b hv hp hOpp
local notation "I₀" => Ray.mutationSourceCenterIdeal b ρ c
local notation "I₁" => Ray.mutationTargetCenterIdeal b ρ hOpp c
local notation "G" => Ray.mutationBlowupIso b ρ hOpp c
local notation "C₀" => Φ.rayIdealSheaf K u
local notation "C₁" => Fan.rayIdealSheaf Ψ K (r u)
local notation "X" => (Φ.finiteFanScheme K)
local notation "X'" => Fan.finiteFanScheme K Ψ
local notation "P(" I ")" => BlowupTower.snoc BlowupTower.nil I
local notation "S" => Spec (CommRingCat.of K)
local notation "f" => (X ↘ S)
local notation "rankTwo" => Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2)
local notation "reverseRay" => Φ.mutationFanCenterRays b (fun _ : Unit ↦ ρ) () hOpp ()
local notation "reverseCenter" =>
  Ray.binomialCenter reverseRay K rankTwo (b.detDualEquiv_self (Ray.primitiveGenerator reverseRay))
    (Ray.surjective_detCharacter reverseRay b) c⁻¹

include hΦ in
/-- In an elementary mutation link on a specified point resolution, a retained
center belongs to the successive strict transform of the new ray divisor if
and only if its original center belonged to the corresponding strict transform.
The selected pivot was moved to the front on the source, and the reverse
pivot comes first on the target. The formula includes infinitely near centers. -/
theorem Ray.mem_strictTransformCenterIndices_mutation_iff
    {W Y Z : Scheme} {n : ℕ} {T : BlowupTower X (n + 1) W}
    {U : BlowupTower (I₀).blowup n Y} {U' : BlowupTower (I₁).blowup n Z}
    (hT : IsClosedPointTower X T)
    (h₀ : IsClosedPointTower X (P(I₀))) (h₁ : IsClosedPointTower X' (P(I₁)))
    (hU : IsClosedPointTower (I₀).blowup U) (hU' : IsClosedPointTower (I₁).blowup U')
    (j : Fin (n + 1)) (e : W ≅ Y) (g : Y ≅ Z) (hg : IsLift (G) U U' g)
    (he : e.hom ≫ U.toBase ≫ (I₀).blowupToBase = T.toBase)
    (hE : pullback e.hom (pullback U.toBase (I₀).blowupExceptionalClass) = T.exceptionalClass j)
    (hTail : ∀ l, pullback e.hom (U.exceptionalClass l) = T.exceptionalClass (j.succAbove l))
    (l : Fin n) :
    l.natAdd 1 ∈ (h₁.append hU').strictTransformCenterIndices (C₁) ↔
      j.succAbove l ∈ hT.strictTransformCenterIndices (C₀) := by
  let : Nonempty Φ.cones := ⟨ρ.toCone⟩
  let : SmoothOfRelativeDimension 2 f := by
    rw [Fan.finiteFanScheme_over K]
    exact ((finrank_eq_card_basis b).trans (Fintype.card_fin 2)) ▸
      hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec K
  let : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  let : IsNoetherian X := isNoetherian_of_finiteType f
  let : TauCeti.AlgebraicGeometry.IsRegular (C₀).subscheme := Φ.isRegular_rayDivisor K hΦ u
  have hdim : topologicalKrullDim (C₀).subscheme = 1 := by
    rw [Φ.rayIdealSheaf_eq_vanishingIdeal_rayGenericPoint K u]
    exact QPainleve.topologicalKrullDim_vanishingIdeal_subscheme K
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension f (n := 2)) _
  have h := hT.strictTransformCoefficients_tail_move_to_front f h₀ hU e j he hE hTail
    (Φ.isEffectiveCartier_rayIdealSheaf K hΦ u) hdim
  have hsection := hg.strictTransformCoefficients_eq hU hU'
    ((I₁).blowupMap (C₁).subschemeι).ker
  rw [ρ.comap_strictRayBoundary_mutationBlowupIso b hOpp c u, h] at hsection
  have happend := IsClosedPointTower.strictTransformCoefficients_append_natAdd h₁ hU' (C₁) l
  rw [strictTransform_snoc, strictTransform_nil] at happend
  rw [IsClosedPointTower.mem_strictTransformCenterIndices,
    IsClosedPointTower.mem_strictTransformCenterIndices, happend, ← hsection, Function.comp_apply]

include hΦ in
/-- The reverse pivot is off the transform of the pivot ray divisor.
The divisor's strict-transform center indices are the original indices with the
pivot deleted, reindexed in retained order after the reverse pivot. -/
theorem Ray.strictTransformCenterIndices_mutation_pivot
    {W Y Z : Scheme} {n : ℕ} {T : BlowupTower X (n + 1) W}
    {U : BlowupTower (I₀).blowup n Y} {U' : BlowupTower (I₁).blowup n Z}
    (hT : IsClosedPointTower X T)
    (h₀ : IsClosedPointTower X (P(I₀))) (h₁ : IsClosedPointTower X' (P(I₁)))
    (hU : IsClosedPointTower (I₀).blowup U) (hU' : IsClosedPointTower (I₁).blowup U')
    (j : Fin (n + 1)) (e : W ≅ Y) (g : Y ≅ Z) (hg : IsLift (G) U U' g)
    (he : e.hom ≫ U.toBase ≫ (I₀).blowupToBase = T.toBase)
    (hE : pullback e.hom (pullback U.toBase (I₀).blowupExceptionalClass) = T.exceptionalClass j)
    (hTail : ∀ l, pullback e.hom (U.exceptionalClass l) = T.exceptionalClass (j.succAbove l))
    (hreverse : (h₁.append hU').baseCenter (Fin.castAdd n (0 : Fin 1)) =
      reverseCenter (IsLocalRing.closedPoint K)) :
    (h₁.append hU').strictTransformCenterIndices ((Ψ).rayIdealSheaf K (r ρ)) =
      (Finset.univ.filter fun l : Fin n ↦
        j.succAbove l ∈ hT.strictTransformCenterIndices (Φ.rayIdealSheaf K ρ)).map
          (Fin.natAddEmb 1) := by
  let : Nonempty (Ψ).cones := ⟨(r ρ).toCone⟩
  let : SmoothOfRelativeDimension 2 (X' ↘ S) := by
    rw [Fan.finiteFanScheme_over K]
    exact rankTwo ▸ (hΨ).smoothOfRelativeDimension_finiteFanSchemeToSpec K
  let : Smooth (X' ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  let : IsNoetherian X' := isNoetherian_of_finiteType (X' ↘ S)
  let k := Fin.castAdd n (0 : Fin 1)
  let h := h₁.append hU'
  have hhead : k ∉ h.strictTransformCenterIndices ((Ψ).rayIdealSheaf K (r ρ)) := by
    intro hm
    have hs := h.baseCenter_mem_support_of_strictTransformCoefficients_ne_zero (X' ↘ S)
      ((Ψ).isEffectiveCartier_rayIdealSheaf K hΨ (r ρ))
      ((h.mem_strictTransformCenterIndices _ k).mp hm)
    change (h₁.append hU').baseCenter (Fin.castAdd n (0 : Fin 1)) ∈ _ at hs
    rw [hreverse] at hs
    have heq := ((reverseRay).binomialCenter_apply_mem_support_rayBoundaryIdeal_iff K rankTwo
      (b.detDualEquiv_self (Ray.primitiveGenerator reverseRay))
      (Ray.surjective_detCharacter reverseRay b) c⁻¹ (r ρ)
        (IsLocalRing.closedPoint K)).mp hs
    rw [mutationFanCenterRays_self] at heq
    have hneg := congrArg Ray.primitiveGenerator ((r).injective heq)
    rw [Ray.primitiveGenerator_ofPrimitiveGenerator] at hneg
    obtain ⟨ℓ, hℓ⟩ := TauCeti.isPrimitive_def.mp ρ.isPrimitiveGenerator.isPrimitive
    have hsign := congrArg ℓ hneg
    rw [map_neg, hℓ] at hsign
    omega
  refine Finset.ext (Fin.addCases (m := 1) (fun a ↦ ?_) (fun l ↦ ?_))
  · rw [Fin.fin_one_eq_zero a]
    simp only [Finset.mem_map, Fin.natAddEmb_apply]
    exact iff_of_false hhead (fun ⟨l, _, hl⟩ ↦ by
      have := congrArg Fin.val hl
      simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
      omega)
  · simpa only [Fin.natAddEmb_apply, Finset.mem_map, Fin.natAdd_inj, exists_eq_right,
      Finset.mem_filter, Finset.mem_univ, true_and] using
      ρ.mem_strictTransformCenterIndices_mutation_iff K b hOpp c hΦ ρ
        hT h₀ h₁ hU hU' j e g hg he hE hTail l

end TauCeti.Toric.Fan
