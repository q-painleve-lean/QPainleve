/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.StrictTransform.Basic
public import QPainleve.Geometry.Toric.Fan.Boundary.Component
public import QPainleve.Geometry.Toric.Fan.InternalBlowup

import QPainleve.Geometry.Toric.Fan.Boundary.Prime
import QPainleve.Geometry.Toric.BaseChange.Boundary.StrictTransform

/-!
# Boundary components of ordered toric blowups

Each ray divisor embeds into the final surface through the fixed reduced boundary.
Its image is the scheme-theoretic strict transform, and these images cover the
final boundary. This includes repeated centers on the same ray.
For subdivisions realized as blowups, the lifted ray divisor is the strict transform
whenever the original generic point lies outside the center.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory QPainleve.BlowupTower TopologicalSpace
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

namespace IsSubdivision

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ)

/-- When a subdivision is identified with a blowup, the strict transform of an old
ray divisor whose generic point lies outside the center is the lifted ray divisor. -/
theorem comap_ker_blowupMap_rayBoundaryIdeal (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular)
    {I : Ψ.algebraicRealization.IdealSheafData} (e : Φ.algebraicRealization ≅ I.blowup)
    (he : e.hom ≫ I.blowupToBase = h.toFanHom.algebraicMap) (ρ : Ψ.Ray)
    (hρ : (Ψ.rayBoundaryPoint hΨ ρ).val ∉ (I.support : Set Ψ.algebraicRealization)) :
    (I.blowupMap (Ψ.rayBoundaryIdeal hΨ ρ).subschemeι).ker.comap e.hom =
      Φ.rayBoundaryIdeal hΦ (h.liftRay ρ) := by
  let J := I.comap Ψ.finiteFanSchemeComplexIso.hom
  let b := blowupIso Ψ.finiteFanSchemeComplexIso (I := J) rfl
  let g := Φ.finiteFanSchemeComplexIso ≪≫ e ≪≫ b.symm
  have hg : g.hom ≫ J.blowupToBase = h.toFanHom.finiteFanSchemeHom ℂ := by
    simp only [g, b, Iso.trans_hom, Iso.symm_hom, Category.assoc, blowupIso_inv_blowupToBase,
      reassoc_of% he, h.toFanHom.algebraicMap_eq_finiteFanSchemeHom, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hout : (Ψ.rayBoundaryChartPoint (R := ℂ) hΨ ρ).val ∉ (J.support : Set _) := by
    simpa only [J, support_comap, Closeds.coe_preimage, Set.mem_preimage,
      Ψ.finiteFanSchemeComplexIso_hom_rayBoundaryChartPoint] using hρ
  have hstrict := h.comap_ker_blowupMap_rayDivisorIdeal ℂ hΦ hΨ g hg ρ hout
  rw [← Ψ.comap_rayBoundaryIdeal_finiteFanSchemeComplexIso,
    ← I.comap_ker_blowupMap_subschemeι_blowupIso _ Ψ.finiteFanSchemeComplexIso (I := J) rfl,
    ← comap_comp, ← Φ.comap_rayBoundaryIdeal_finiteFanSchemeComplexIso] at hstrict
  simpa only [g, b, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, comap_comp, ← comap_comp _ Φ.finiteFanSchemeComplexIso.inv,
    Iso.inv_hom_id, comap_id] using congrArg (comap · Φ.finiteFanSchemeComplexIso.inv) hstrict

end IsSubdivision

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [h₀ : Nonempty Φ.cones] {n : ℕ}
  (hΦ : Φ.IsRegular)

local notation "toricBoundary" => Φ.boundaryIdeal h₀
local notation "eD" => Φ.boundarySubschemeComplexIso h₀
local notation "eR[" h "," ρ "]" => Φ.rayDivisorSubschemeComplexIso h ρ
local notation "C[" h "," ρ "]" =>
  Iso.inv (eR[h,ρ]) ≫ Ray.boundaryComponentι ℂ ρ h ≫ Iso.hom (eD)
local notation "center[" ρ "," b "," a "]" =>
  comapEffectiveCartier (Iso.inv (eD)) (Ray.internalCenter b ρ a)

private theorem isEffectiveCartier_comap_center (hΦ : Φ.IsRegular)
    (b : Module.Basis (Fin 2) ℤ N) (ρ τ : Φ.Ray) (a : ℂˣ) :
    ((center[ρ,b,a]).val.comap C[hΦ,τ]).IsEffectiveCartier := by
  rw [comapEffectiveCartier_val, ← comap_comp, Category.assoc, Category.assoc,
    (eD).hom_inv_id, Category.comp_id, comap_comp]
  exact (ρ.isEffectiveCartier_comap_internalCenter b a hΦ τ).comap (eR[hΦ,τ]).inv


variable (J : Fin n →
  {K : (Φ.boundaryIdeal inferInstance).subscheme.IdealSheafData // K.IsEffectiveCartier})

local notation "model" => alongBoundary (subschemeι toricBoundary) J
local notation "strictIdeal" ρ:arg => strictTransform (Φ.rayBoundaryIdeal hΦ ρ)
  (WithBoundary.toTower (Sigma.snd model))

/-- The closed embedding of an original ray divisor through the fixed reduced boundary
defines its strict transform in the final surface if each center restricts to a Cartier
ideal on that ray. -/
theorem strictTransform_rayBoundaryIdeal_alongBoundary (ρ : Φ.Ray)
    (hρ : ∀ j, ((J j).val.comap (C[hΦ,ρ])).IsEffectiveCartier) :
    strictIdeal ρ = (C[hΦ,ρ] ≫ (model).2.boundaryι).ker := by
  simpa only [Φ.boundaryComponentι_comp_subschemeι_complexComparison, ker_subschemeι] using
    strictTransform_ker_comp_alongBoundary (toricBoundary).subschemeι (C[hΦ,ρ]) J hρ

/-- Each strict transform of a toric ray divisor in the ordered blowup model is integral. -/
theorem isIntegral_strictTransform_rayBoundaryIdeal (ρ : Φ.Ray)
    (hρ : ∀ j, ((J j).val.comap (C[hΦ,ρ])).IsEffectiveCartier) :
    IsIntegral (strictIdeal ρ).subscheme := by
  have : IsIntegral (Φ.rayBoundaryIdeal hΦ ρ).subscheme := by
    rw [rayBoundaryIdeal_def]
    exact isIntegral_subscheme_vanishingIdeal (isIrreducible_singleton.closure)
  rw [strictTransform_rayBoundaryIdeal_alongBoundary hΦ J ρ hρ]
  exact IsIntegral.of_isIso (C[hΦ,ρ] ≫ (model).2.boundaryι).toImage

/-- The reduced boundary of the ordered model is supported on the union of its strict
ray divisors. -/
theorem support_ker_alongBoundary_boundaryι
    (hJ : ∀ j (ρ : Φ.Ray), ((J j).val.comap (C[hΦ,ρ])).IsEffectiveCartier) :
    ((model).2.boundaryι.ker.support : Set (model).1) =
      ⋃ ρ : Φ.Ray, ((strictIdeal ρ).support : Set (model).1) := by
  let j := (model).2.boundaryι
  rw [j.support_ker, j.isClosedEmbedding.isClosed_range.closure_eq, ← Set.image_univ (f := j),
    ← Φ.iUnion_range_boundaryComponentι_complexComparison hΦ, Set.image_iUnion]
  refine Set.iUnion_congr fun ρ ↦ ?_
  rw [← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base,
    strictTransform_rayBoundaryIdeal_alongBoundary hΦ J ρ (fun j ↦ hJ j ρ)]
  let k := C[hΦ,ρ] ≫ j
  exact (k.support_ker.trans k.isClosedEmbedding.isClosed_range.closure_eq).symm

/-- The ray component embedded through the fixed boundary is the strict transform of
the ray divisor in the ordered internal model. -/
theorem ker_boundaryComponentι_internalBlowupTower
    (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray) (c : Fin n → ℂˣ)
    (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    (C[hΦ,ρ] ≫ (internalBlowupTower b s c).2.boundaryι).ker =
      strictTransform (Φ.rayBoundaryIdeal hΦ ρ) (internalBlowupTower b s c).2.toTower := by
  let D := (Φ.boundaryIdeal inferInstance).subschemeι
  let J (k : Fin n) := center[s k,b,c k]
  let P (M : Σ Z, WithBoundary D n Z) :=
    (C[hΦ,ρ] ≫ M.2.boundaryι).ker =
      strictTransform (Φ.rayBoundaryIdeal hΦ ρ) M.2.toTower
  apply (congrArg P (internalBlowupTower_eq_alongBoundary b s c)).mpr
  exact (strictTransform_rayBoundaryIdeal_alongBoundary hΦ J ρ
    (fun k ↦ isEffectiveCartier_comap_center hΦ b (s k) ρ (c k))).symm

/-- The boundary of the ordered internal model is supported on the union of the
strict transforms of the ray divisors, also for repeated centers. -/
theorem support_ker_internalBlowupTower_boundaryι
    (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray) (c : Fin n → ℂˣ)
    (hΦ : Φ.IsRegular) :
    ((internalBlowupTower b s c).2.boundaryι.ker.support : Set (internalBlowupTower b s c).1) =
      ⋃ ρ : Φ.Ray, (strictTransform (Φ.rayBoundaryIdeal hΦ ρ)
        (internalBlowupTower b s c).2.toTower).support := by
  rw [internalBlowupTower_eq_alongBoundary]
  exact support_ker_alongBoundary_boundaryι hΦ _
    (fun k ρ ↦ isEffectiveCartier_comap_center hΦ b (s k) ρ (c k))

end TauCeti.Toric.Fan

namespace TauCeti.Toric.Fan

universe u

section OrderedModel

variable (k : Type u) [Field k] {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones] {n : ℕ}
  (hΦ : Φ.IsRegular) (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray) (c : Fin n → kˣ)

local notation "model" => internalBlowupModel b s c
local notation "rayι" ρ:arg => Ray.boundaryComponentι k ρ hΦ ≫
  WithBoundary.boundaryι (Sigma.snd model)
local notation "strictIdeal" ρ:arg =>
  strictTransform (Φ.rayDivisorIdeal k hΦ ρ) (WithBoundary.toTower (Sigma.snd model))

/-- The strict transform of a ray divisor is its closed immersion through the fixed boundary. -/
theorem ker_boundaryComponentι_internalBlowupModel (ρ : Φ.Ray) :
    (rayι ρ).ker = strictIdeal ρ := by
  let J (j : Fin n) := (s j).internalCenter b (c j)
  simpa only [Ray.boundaryComponentι_subschemeι, ker_subschemeι] using
    (strictTransform_ker_comp_alongBoundary (Φ.toricBoundaryIdeal k inferInstance).subschemeι
      (ρ.boundaryComponentι k hΦ) J
      (fun j ↦ (s j).isEffectiveCartier_comap_internalCenter b (c j) hΦ ρ)).symm

/-- Each strict ray divisor in the ordered model is integral. -/
theorem isIntegral_strictTransform_rayDivisorIdeal_internalBlowupModel (ρ : Φ.Ray) :
    IsIntegral (strictIdeal ρ).subscheme := by
  rw [← ker_boundaryComponentι_internalBlowupModel k hΦ b s c ρ]
  exact IsIntegral.of_isIso (rayι ρ).toImage

/-- The strict boundary is supported on the union of the strict ray divisors. -/
theorem support_ker_internalBlowupModel_boundaryι :
    ((model).2.boundaryι.ker.support : Set (model).1) =
      ⋃ ρ : Φ.Ray, ((strictIdeal ρ).support : Set (model).1) := by
  rw [support_internalBlowupModelBoundary_eq_iUnion_closure hΦ b s c]
  refine Set.iUnion_congr fun ρ ↦ ?_
  rw [← range_rayComponent_internalBlowupModelBoundaryPrimeEquiv hΦ b s c ρ,
    ← ker_boundaryComponentι_internalBlowupModel k hΦ b s c ρ, (rayι ρ).support_ker,
    (rayι ρ).isClosedEmbedding.isClosed_range.closure_eq]

end OrderedModel

variable (k : Type) [Field k] {N V : Type} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones]

/-- The ray component embedded through the lifted boundary of a single internal blowup
defines the same ideal as its scheme-theoretic strict transform. -/
theorem ker_comp_boundaryι_eq_blowupMap (b : Module.Basis (Fin 2) ℤ N)
    (hΦ : Φ.IsRegular) (u w : Φ.Ray) (d : kˣ)
    (I : (Φ.finiteFanScheme k).IdealSheafData)
    (hI : I = (u.internalCenter b d).val.map (Φ.toricBoundaryIdeal k inferInstance).subschemeι)
    (j : (Φ.toricBoundaryIdeal k inferInstance).subscheme ⟶ I.blowup)
    (hj : j ≫ I.blowupToBase = (Φ.toricBoundaryIdeal k inferInstance).subschemeι) :
    (w.boundaryComponentι k hΦ ≫ j).ker =
      (I.blowupMap (Φ.rayDivisorIdeal k hΦ w).subschemeι).ker := by
  have hproj : (w.boundaryComponentι k hΦ ≫ j) ≫ I.blowupToBase =
      (Φ.rayDivisorIdeal k hΦ w).subschemeι := by
    simp only [Category.assoc, hj, Ray.boundaryComponentι_subschemeι]
  have hCartier : (I.comap (Φ.rayDivisorIdeal k hΦ w).subschemeι).IsEffectiveCartier := by
    rw [hI, ← Ray.boundaryComponentι_subschemeι, comap_comp,
      comap_map_of_isClosedImmersion, Ray.internalCenter_val]
    exact u.isEffectiveCartier_comap_ker_binomialCenterOnBoundary k hΦ
      (by simpa using Module.finrank_eq_card_basis b) (b.detDualEquiv_self _)
      (u.surjective_detCharacter b) d w
  rw [I.eq_blowupLift hCartier hproj, ker_blowupLift, ker_blowupMap]

end TauCeti.Toric.Fan
