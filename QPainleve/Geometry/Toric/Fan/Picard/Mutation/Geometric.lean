/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Picard
public import QPainleve.Geometry.Toric.Fan.Mutation.Boundary
public import QPainleve.Geometry.Toric.Fan.Picard.Mutation.Basic
public import QPainleve.Geometry.Toric.Fan.Picard.Mutation.Pivot

import QPainleve.AlgebraicGeometry.Blowup.StrictTransform.Reduced
import QPainleve.Geometry.Toric.Fan.Boundary.SelfIntersection
import QPainleve.Geometry.Toric.Fan.InternalBlowup
import QPainleve.Geometry.Toric.Fan.Picard.Mutation.Ruling
import QPainleve.Geometry.Toric.Fan.Picard.StrictTransform
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Geometric Picard pullback for toric mutation

The pivot blowup isomorphism carries each strict ray divisor to the divisor of the
sheared ray. The comparison uses the generic points on the pivot-fiber complement.
Together with the exceptional pullback, this gives the geometric Picard action of the
elementary transformation in Gross, Hacking and Keel, [*Birational geometry of
cluster algebras*, §3.1 and the proof of Theorem 5.6](https://arxiv.org/html/1309.2573v2#S3.SS1).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Module PointedCone Scheme
open Scheme.IdealSheafData TopologicalSpace
open TauCeti.AlgebraicGeometry LineBundleClass
open QPainleve.BlowupTower

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {Φ : Fan i} (b : Basis (Fin 2) ℤ N) (ρ : Φ.Ray)
  (hOpp : hull ℝ {i (-ρ.primitiveGenerator)} ∈ Φ.cones) (c : ℂˣ)
  (hΦ : Φ.IsRegular)

local notation "v" => Ray.primitiveGenerator ρ
local notation "hv" => Ray.primitiveGenerator_ne_zero ρ
local notation "hp" => Ray.hull_primitiveGenerator_mem ρ
local notation "Ψ" => Φ.mutationFan b hv hp hOpp
local notation "hΨ" => Iff.mpr (Φ.isRegular_mutationFan_iff b hv hp hOpp) hΦ
local notation "r" => Φ.mutationFanRayEquiv b hv hp hOpp
local notation "f₀" => Fan.finiteFanSchemeComplexIso Φ
local notation "f₁" => Fan.finiteFanSchemeComplexIso Ψ
local notation "J₀" => Ray.mutationSourceCenterIdeal b ρ c
local notation "J₁" => Ray.mutationTargetCenterIdeal b ρ hOpp c
local notation "I₀" => Scheme.IdealSheafData.comap J₀ (Iso.inv f₀)
local notation "I₁" => Scheme.IdealSheafData.comap J₁ (Iso.inv f₁)
local notation "e₀" => blowupIso (Iso.symm f₀) (Eq.refl I₀)
local notation "e₁" => blowupIso (Iso.symm f₁) (Eq.refl I₁)
local notation "G" => Iso.trans e₀ (Iso.trans (Ray.mutationBlowupIso b ρ hOpp c) (Iso.symm e₁))
local notation "P(" I ")" => QPainleve.BlowupTower.snoc QPainleve.BlowupTower.nil I

/-- The pivot isomorphism expressed on the compared blowups carries the algebraic
strict ray divisors to the same strict transforms as the coefficient-field construction. -/
theorem Ray.comap_strictRayBoundary_mutationBlowupIso_complexComparison (u : Φ.Ray) :
    ((I₁).blowupMap ((Ψ).rayBoundaryIdeal hΨ (r u)).subschemeι).ker.comap (G).hom =
      ((I₀).blowupMap (Φ.rayBoundaryIdeal hΦ u).subschemeι).ker := by
  let : Nonempty Φ.cones := ⟨ρ.toCone⟩
  let : Nonempty (Ψ).cones := ⟨((r) ρ).toCone⟩
  have hs : ((J₀).blowupMap (Φ.rayDivisorIdeal ℂ hΦ u).subschemeι).ker.comap (e₀).hom =
      ((I₀).blowupMap (Φ.rayBoundaryIdeal hΦ u).subschemeι).ker := by
    rw [comap_ker_blowupMap_subschemeι_blowupIso J₀ (Φ.rayDivisorIdeal ℂ hΦ u)
      (Iso.symm f₀) (Eq.refl I₀),
      Iso.symm_hom, ← comap_rayBoundaryIdeal_finiteFanSchemeComplexIso,
      ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have ht : ((J₁).blowupMap ((Ψ).rayDivisorIdeal ℂ hΨ (r u)).subschemeι).ker.comap (e₁).hom =
      ((I₁).blowupMap ((Ψ).rayBoundaryIdeal hΨ (r u)).subschemeι).ker := by
    rw [comap_ker_blowupMap_subschemeι_blowupIso J₁ ((Ψ).rayDivisorIdeal ℂ hΨ (r u))
      (Iso.symm f₁) (Eq.refl I₁),
      Iso.symm_hom, ← comap_rayBoundaryIdeal_finiteFanSchemeComplexIso,
      ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have hw : (G).hom ≫ (e₁).hom = (e₀).hom ≫ (ρ.mutationBlowupIso b hOpp c).hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← ht, ← Scheme.IdealSheafData.comap_comp, hw, Scheme.IdealSheafData.comap_comp,
    ρ.comap_strictRayBoundary_mutationBlowupIso b hOpp c hΦ u, hs]

private theorem exists_strictRayClass_blowup_binomialCenter [Nonempty Φ.cones]
    [DecidableEq Φ.Ray] (u : Φ.Ray) (I : Φ.algebraicRealization.IdealSheafData)
    (hI : I = I₀) :
    ∃ h : (I.blowupMap (Φ.rayBoundaryIdeal hΦ u).subschemeι).ker.IsEffectiveCartier,
      (LineBundleClass.mk h.toInvertibleSheaf)⁻¹ =
        ((P(I)).picardHom (markedBoundaryMap hΦ (fun _ : Fin 1 ↦ ρ) (Pi.single u 1))).toMul := by
  let d := Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2)
  let e := Φ.boundarySubschemeComplexIso inferInstance
  let centers : Fin 1 → _ := fun _ ↦ comapEffectiveCartier e.inv (ρ.internalCenter b c)
  have hc (j : Fin 1) : (centers j).val =
      (ρ.binomialCenterOnBoundary d (b.detDualEquiv_self v)
        (ρ.surjective_detCharacter b) c ≫ e.hom).ker :=
    ρ.comapEffectiveCartier_internalCenter_val b c e
  let m : Fin 1 → N →+ ℤ := fun _ ↦ (b.detDualEquiv v).toAddMonoidHom
  let T := alongBoundary (Φ.boundaryIdeal inferInstance).subschemeι centers
  let hT := isClosedPointTower_alongBoundary_binomialCenters d (fun _ ↦ ρ) m
    (fun _ ↦ b.detDualEquiv_self v) (fun _ ↦ ρ.surjective_detCharacter b)
    (fun _ ↦ c) centers hc
  have hdim : SmoothOfRelativeDimension 2 Φ.algebraicRealizationStructureMap :=
    d ▸ Φ.smoothOfRelativeDimension_algebraicRealizationStructureMap hΦ
  have hS := hT.isEffectiveCartier_strictTransform Φ.algebraicRealizationStructureMap
    (Φ.isEffectiveCartier_rayBoundaryIdeal hΦ u)
  have hmark := picardHom_markedBoundaryMap_single hΦ d (fun _ ↦ ρ) m
    (fun _ ↦ b.detDualEquiv_self v) (fun _ ↦ ρ.surjective_detCharacter b)
    (fun _ ↦ c) centers hc hT u
  rw [strictRayBoundaryClass_eq hΦ d T.2.toTower hT u hS] at hmark
  let D := (Φ.boundaryIdeal inferInstance).subschemeι
  let a := markedBoundaryMap hΦ (fun _ : Fin 1 ↦ ρ) (Pi.single u 1)
  let statement (A : Σ Y, WithBoundary D 1 Y) :=
    ∃ h : (A.2.toTower.strictTransform (Φ.rayBoundaryIdeal hΦ u)).IsEffectiveCartier,
      (LineBundleClass.mk h.toInvertibleSheaf)⁻¹ = (A.2.toTower.picardHom a).toMul
  let extend (A : Σ Y, WithBoundary D 0 Y) : Σ Y, WithBoundary D 1 Y :=
    ⟨_, A.2.snoc (centers 0).val (centers 0).property⟩
  have hT' : T = extend ⟨_, WithBoundary.nil D⟩ :=
    (alongBoundary_succ D centers).trans (congrArg extend (alongBoundary_zero D _))
  have hclass : statement T := ⟨hS, congrArg Additive.toMul hmark.symm⟩
  obtain ⟨hS', hclass'⟩ := (congrArg statement hT').mp hclass
  let K := (centers 0).val.map (WithBoundary.nil D).boundaryι
  have hmap : K = I := by
    dsimp only [K, centers]
    rw [WithBoundary.boundaryι_nil, hI, Ray.mutationSourceCenterIdeal_eq,
      comapEffectiveCartier_val, ← map_hom_eq_comap_inv, ← map_hom_eq_comap_inv]
    simpa only [Scheme.IdealSheafData.map_ker] using
      ρ.map_internalCenter_subschemeι_complexComparison b c
  clear hI
  subst I
  have hTower : (extend ⟨_, WithBoundary.nil D⟩).2.toTower = P(K) := by
    simp only [extend, WithBoundary.toTower_snoc, WithBoundary.toTower_nil, K]
  have hStrict : (extend ⟨_, WithBoundary.nil D⟩).2.toTower.strictTransform
      (Φ.rayBoundaryIdeal hΦ u) = (K.blowupMap (Φ.rayBoundaryIdeal hΦ u).subschemeι).ker := by
    rw [hTower, strictTransform_snoc, strictTransform_nil]
  refine ⟨hStrict ▸ hS', ?_⟩
  rw [← LineBundleClass.mk_toInvertibleSheaf_congr hS' _ hStrict, hclass', hTower]

section Marking

local notation "s" => fun _ : Fin 1 ↦ ρ
local notation "t" => Φ.mutationFanCenterRays b s 0 hOpp
local notation "M" => mutationPicardEquiv b s 0 hOpp hΦ
local notation "hΦ₀" => Nonempty.intro (Ray.toCone Φ ρ)
local notation "hΨ₀" => Nonempty.intro (Ray.toCone Ψ ((r) ρ))
local notation "P₀" => P(I₀)
local notation "P₁" => P(I₁)

private theorem pullback_mutationBlowupIso_markedBoundaryMap [DecidableEq Φ.Ray]
    [DecidableEq (Ψ).Ray] (u : Φ.Ray) :
    letI : Nonempty Φ.cones := hΦ₀
    letI : Nonempty (Ψ).cones := hΨ₀
    pullback (G).hom ((P₁).picardHom (markedBoundaryMap (hΨ) (t)
        (Pi.single ((r) u) 1))).toMul =
      ((P₀).picardHom (markedBoundaryMap hΦ s (Pi.single u 1))).toMul := by
  let : Nonempty Φ.cones := hΦ₀
  let : Nonempty (Ψ).cones := hΨ₀
  have hI₁ : (I₁) = Scheme.IdealSheafData.comap (((t) 0).mutationSourceCenterIdeal b c⁻¹)
      (Iso.inv f₁) := by
    rw [Ray.mutationTargetCenterIdeal_eq, Ray.mutationSourceCenterIdeal_eq,
      mutationFanCenterRays_self, mutationFanCenterRays_self]
  obtain ⟨hS, hclassS⟩ := exists_strictRayClass_blowup_binomialCenter b ρ c hΦ u (I₀) rfl
  obtain ⟨hT, hclassT⟩ := exists_strictRayClass_blowup_binomialCenter b ((t) 0) c⁻¹
    (hΨ) ((r) u) (I₁) hI₁
  have hsingle : (fun _ : Fin 1 ↦ (t) 0) = t := by
    funext j
    rw [Subsingleton.elim j 0]
  rw [hsingle] at hclassT
  have hRay := ρ.comap_strictRayBoundary_mutationBlowupIso_complexComparison b hOpp c hΦ u
  let hPull := hRay.symm ▸ hS
  rw [← hclassT, pullback_inv, hT.pullback_mk_toInvertibleSheaf hPull,
    LineBundleClass.mk_toInvertibleSheaf_congr hPull hS hRay, hclassS]

private theorem pullback_mutationBlowupIso_picardHom_pivot :
    pullback (G).hom ((P₁).picardHom (0, Pi.single (0 : Fin 1) 1)).toMul =
      ((P₀).picardHom ((M) (0, Pi.single (0 : Fin 1) 1))).toMul := by
  rw [mutationPicardEquiv_exceptional_pivot, picardHom_apply_single]
  have hE : (P₁).exceptionalClass 0 = (I₁).blowupExceptionalClass := by
    rw [← Fin.last_zero, exceptionalClass_snoc_last, blowupExceptionalClass_def]
  rw [hE, zpow_one, picardHom_snoc_apply_toMul, picardHom_nil, Fin.last_zero,
    Pi.neg_apply, Pi.single_eq_same, zpow_neg_one, ← div_eq_mul_inv]
  let a := fun u : Φ.Ray ↦ max (b.det ![u.primitiveGenerator, v]) 0
  let : Nonempty Φ.cones := hΦ₀
  have hRay := Φ.pullback_rayDivisorToPicard_of_rayPoints hΦ f₀
    (Φ.finiteFanSchemeComplexIso_hom_rayBoundaryChartPoint hΦ) a
  have hFiber : pullback (Iso.inv f₀) (Φ.rayChartDivisorToPicard ℂ hΦ a).toMul =
      (Φ.mutationFiberClass b ρ hΦ).toMul := by
    rw [← hRay, pullback_comp, Iso.inv_hom_id, pullback_id, mutationFiberClass_eq]
  have hTarget : pullback (e₁).inv (I₁).blowupExceptionalClass = (J₁).blowupExceptionalClass := by
    rw [← (J₁).pullback_blowupExceptionalClass (Iso.symm f₁) (Eq.refl I₁),
      pullback_comp, Iso.inv_hom_id, pullback_id]
  simp only [Iso.trans_hom, Iso.symm_hom, ← pullback_comp, hTarget,
    ρ.pullback_blowupExceptionalClass_mutationBlowupIso ℂ b hOpp c hΦ]
  rw [← pullbackHom_apply (e₀).hom, map_div, pullbackHom_apply, pullbackHom_apply]
  rw [pullback_comp, blowupIso_hom_blowupToBase, Iso.symm_hom, ← pullback_comp, hFiber,
    (J₀).pullback_blowupExceptionalClass (Iso.symm f₀) (Eq.refl I₀)]

/-- In the Picard markings of the two global pivot blowups, geometric pullback is the
marked mutation equivalence on the entire Picard group. -/
theorem Ray.pullback_mutationBlowupIso_picardHom
    (a : Additive (LineBundleClass (Ψ).algebraicRealization) × (Fin 1 → ℤ)) :
    pullback (G).hom ((P₁).picardHom a).toMul = ((P₀).picardHom ((M) a)).toMul := by
  classical
  let : Nonempty Φ.cones := hΦ₀
  let : Nonempty (Ψ).cones := hΨ₀
  let f := (pullbackHom (G).hom).toAdditive.toIntLinearMap.comp ((P₁).picardHom)
  let g := ((P₀).picardHom).comp (M).toLinearMap
  have hD : f.comp (markedBoundaryMap (hΨ) (t)) = g.comp (markedBoundaryMap (hΨ) (t)) := by
    apply (Pi.basisFun ℤ (Ψ).Ray).ext
    intro u
    obtain ⟨u, rfl⟩ := (r).surjective u
    apply Additive.toMul.injective
    simp only [Pi.basisFun_apply, f, g, LinearMap.comp_apply, LinearEquiv.coe_coe,
      AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply, pullbackHom_apply,
      toMul_ofMul, mutationPicardEquiv_markedBoundaryMap, Pi.single_comp_equiv,
      Equiv.symm_apply_apply]
    exact pullback_mutationBlowupIso_markedBoundaryMap b ρ hOpp c hΦ u
  have hE : f.comp (LinearMap.inr ℤ _ _) = g.comp (LinearMap.inr ℤ _ _) := by
    apply (Pi.basisFun ℤ (Fin 1)).ext
    intro j
    rw [Subsingleton.elim j 0]
    apply Additive.toMul.injective
    simpa only [Pi.basisFun_apply, f, g, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.inr_apply, AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply,
      pullbackHom_apply, toMul_ofMul] using
      pullback_mutationBlowupIso_picardHom_pivot b ρ hOpp c hΦ
  -- Replace each total ray class by its strict class plus its exceptional contribution.
  obtain ⟨A, hA⟩ := (Ψ).rayDivisorToPicard_surjective (hΨ) a.1
  let z j := A ((t) j) + a.2 j
  have ha : markedBoundaryMap (hΨ) (t) A + (0, z) = a := by
    refine Prod.ext (by simpa only [markedBoundaryMap_apply, Prod.fst_add, add_zero] using hA) ?_
    funext j
    simp only [markedBoundaryMap_apply, Prod.snd_add, Pi.add_apply, z]
    exact neg_add_cancel_left (A ((t) j)) (a.2 j)
  have hfg : f a = g a := by
    rw [← ha, map_add, map_add]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun hD A) (LinearMap.congr_fun hE z)
  simpa only [f, g, LinearMap.comp_apply, LinearEquiv.coe_coe, AddMonoidHom.coe_toIntLinearMap,
    MonoidHom.toAdditive_apply_apply, pullbackHom_apply, toMul_ofMul] using
    congrArg Additive.toMul hfg

/-- The pivot Picard formula commutes with pulling the two base classes through the
comparison of fan schemes. The two exceptional coordinates remain the same. -/
theorem Ray.pullback_mutationBlowupIso_picardHom_of_comparedBases
    (a : Additive (LineBundleClass (Ψ).algebraicRealization) × (Fin 1 → ℤ)) :
    let a' := ((M) a)
    pullback (ρ.mutationBlowupIso b hOpp c).hom
        ((P(J₁)).picardHom (Additive.ofMul (pullback (f₁).hom a.1.toMul), a.2)).toMul =
      ((P(J₀)).picardHom (Additive.ofMul (pullback (f₀).hom a'.1.toMul), a'.2)).toMul := by
  intro a'
  have hnil₀ : IsLift (f₀).symm nil nil (f₀).symm := IsLift.nil_iff.mpr rfl
  have hnil₁ : IsLift (f₁).symm nil nil (f₁).symm := IsLift.nil_iff.mpr rfl
  have h₀ : IsLift (f₀).symm (P₀) (P(J₀)) (e₀) :=
    hnil₀.snoc (rfl : (J₀).comap (f₀).inv = I₀)
  have h₁ : IsLift (f₁) (P(J₁)) (P₁) (e₁).symm :=
    (hnil₁.snoc (rfl : (J₁).comap (f₁).inv = I₁)).symm
  have hinj : Function.Injective (pullback (e₀).hom) := by
    intro x y heq
    simpa only [pullback_comp, Iso.inv_hom_id, pullback_id] using
      congrArg (pullback (e₀).inv) heq
  apply hinj
  rw [← h₁.pullback_picardHom a.1 a.2, pullback_comp, pullback_comp, Category.assoc]
  change pullback (G).hom ((P₁).picardHom a).toMul = _
  rw [ρ.pullback_mutationBlowupIso_picardHom b hOpp c hΦ a, h₀.pullback_picardHom,
    toMul_ofMul, Iso.symm_hom, pullback_comp, Iso.inv_hom_id, pullback_id, ofMul_toMul]

end Marking

section Ordered

variable {n : ℕ} (s : Fin (1 + n) → Φ.Ray)

local notation "k" => Fin.castAdd n (0 : Fin 1)
local notation "p" => s (k)

local notation "oppositeMem" => hull ℝ {i (-Ray.primitiveGenerator (p))} ∈ Φ.cones
local notation "Ψₙ(" h ")" => Φ.mutationFan b (Ray.primitiveGenerator_ne_zero (p))
  (Ray.hull_primitiveGenerator_mem (p)) h
local notation "f₁ₙ(" h ")" => Fan.finiteFanSchemeComplexIso (Ψₙ(h))
local notation "I₀ₙ" => Scheme.IdealSheafData.comap (Ray.mutationSourceCenterIdeal b (p) c)
  (Iso.inv f₀)
local notation "I₁ₙ(" h ")" => Scheme.IdealSheafData.comap (Ray.mutationTargetCenterIdeal b (p) h c)
  (Iso.inv (f₁ₙ(h)))
local notation "Gₙ(" h ")" => Iso.trans (blowupIso (Iso.symm f₀) (Eq.refl I₀ₙ))
  (Iso.trans (Ray.mutationBlowupIso b (p) h c)
    (Iso.symm (blowupIso (Iso.symm (f₁ₙ(h))) (Eq.refl (I₁ₙ(h))))))
local notation "Mₙ(" h ")" => mutationPicardEquiv b s (k) h hΦ
local notation "P₀" => P(I₀ₙ)
local notation "P₁(" h ")" => P(I₁ₙ(h))

/-- The Picard change of marking for one toric mutation also describes every lift
through matching ordered towers after the pivot. Coordinates are ordered with
the selected center first in both models. -/
theorem pullback_mutationBlowupIso_lift_picardHom (hOppₙ : oppositeMem) {X Y : Scheme}
    {T : QPainleve.BlowupTower (I₀ₙ).blowup n X}
    {S : QPainleve.BlowupTower (I₁ₙ(hOppₙ)).blowup n Y}
    {e : X ≅ Y} (he : IsLift (Gₙ(hOppₙ)) T S e)
    (a : Additive (LineBundleClass (Ψₙ(hOppₙ)).algebraicRealization) × (Fin (1 + n) → ℤ)) :
    pullback e.hom (((P₁(hOppₙ)).append S).picardHom a).toMul =
      (((P₀).append T).picardHom ((Mₙ(hOppₙ)) a)).toMul := by
  obtain ⟨hpivot, hrest⟩ := mutationPicardEquiv_pivot_split b s (k) hOppₙ hΦ a
  have hfirst (j : Fin 1) : j.castAdd n = k := by rw [Subsingleton.elim j 0]
  have hnext (j : Fin n) : j.natAdd 1 ≠ k := by
    simp [Fin.ext_iff]
  rw [picardHom_append, he.pullback_picardHom,
    Ray.pullback_mutationBlowupIso_picardHom b (p) hOppₙ c hΦ, ofMul_toMul]
  rw [picardHom_append]
  exact congrArg (fun z ↦ (T.picardHom z).toMul)
    (Prod.ext (congrArg (P₀).picardHom (by simpa only [hfirst] using hpivot.symm))
      (funext fun j ↦ (hrest _ (hnext j)).symm))

end Ordered

section Ruling

open QPainleve

local notation "X" => Φ.algebraicRealization
local notation "X'" => Fan.algebraicRealization Ψ
local notation "q" => Ray.ofPrimitiveGenerator ρ.isPrimitiveGenerator.isPrimitive.neg hOpp
local notation "F" => mutationFiberClass b ρ hΦ
local notation "F'" => mutationFiberClass b (r ρ) hΨ

variable {n : ℕ} {Y : Scheme.{0}}

local notation "k" => Fin.castAdd n (0 : Fin 1)
local notation "s" => (fun _ : Fin (1 + n) ↦ ρ)

/-- The mutation lift transports a line class with ruling coordinates `(a, d)`
and ordered exceptional coefficients `x`. Use the pivot ray as section when
`onSection = true` and the opposite ray otherwise. The new ruling coordinates
are `(a + x k + if onSection then d else 0, d)`, where `k` is the first stage.
The new first exceptional coefficient is `-d - x k`, and the tail stays fixed. -/
theorem picardHom_transport_mutation {Z : Scheme}
    {T : BlowupTower (I₀).blowup n Y} {U : BlowupTower (I₁).blowup n Z}
    {e : Y ≅ Z} (he : IsLift G T U e) (onSection : Bool) (a d : ℤ)
    (x : Fin (1 + n) → ℤ) :
    let : Nonempty Φ.cones := ⟨ρ.toCone⟩
    let : Nonempty (Ψ).cones := ⟨(r ρ).toCone⟩
    let : ∀ x : X, UniqueFactorizationMonoid ((X).presheaf.stalk x) :=
      Φ.uniqueFactorizationMonoid_stalk_algebraicRealization hΦ
    let : ∀ x : X', UniqueFactorizationMonoid ((X').presheaf.stalk x) :=
      (Ψ).uniqueFactorizationMonoid_stalk_algebraicRealization hΨ
    let τ := if onSection then ρ else q
    let S := Additive.ofMul (primeDivisorClass (Φ.rayBoundaryPoint hΦ τ))
    let S' := Additive.ofMul (primeDivisorClass ((Ψ).rayBoundaryPoint hΨ (r τ)))
    pullback e.inv (((P(I₀)).append T).picardHom (a • F + d • S, x)).toMul =
      (((P(I₁)).append U).picardHom ((a + x k + (if onSection then d else 0)) • F' + d • S',
        Function.update x k (-d - x k))).toMul := by
  intro h₀ h₁ huf₀ huf₁ τ S S'
  let := h₀
  let := h₁
  let := huf₀
  let := huf₁
  let w := ((a + x k + (if onSection then d else 0)) • F' + d • S',
        Function.update x k (-d - x k))
  have hw : (mutationPicardEquiv b s k hOpp hΦ).symm (a • F + d • S, x) = w :=
    mutationPicardEquiv_symm_apply_ruling b s k hOpp hΦ onSection a d x
  have h := pullback_mutationBlowupIso_lift_picardHom b c hΦ s hOpp he w
  rw [← hw, LinearEquiv.apply_symm_apply, hw] at h
  rw [← h, pullback_comp, Iso.inv_hom_id, pullback_id]

end Ruling

end TauCeti.Toric.Fan
