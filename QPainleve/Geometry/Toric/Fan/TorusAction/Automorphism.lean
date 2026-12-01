/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Boundary.StrictTransform
public import QPainleve.Geometry.Toric.Fan.TorusAction.InternalBlowup

import QPainleve.AlgebraicGeometry.Blowup.Tower.Automorphism
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Component
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Integral
import QPainleve.Geometry.Toric.BaseChange.Fan.Map
import QPainleve.Geometry.Toric.CharacterTorus.CenterAlignment
import QPainleve.Geometry.Toric.Fan.Boundary.Automorphism
import QPainleve.Geometry.Toric.Fan.Picard.Translation
import QPainleve.Geometry.Toric.Fan.Smooth
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Picard-trivial automorphisms of ordered internal toric blowups

An automorphism of the ordered internal model that fixes the Picard group and
each strict boundary component descends to a translation of the toric model.
The center ideals force the translating character to be trivial on the charge
image, and every such translation lifts uniquely. The centers can repeat.

This is the ordered internal blowup calculation in the proof of Proposition 2.6
of Gross, Hacking and Keel, *Moduli of surfaces with an anti-canonical cycle*.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Multiplicative QPainleve.BlowupTower TopologicalSpace
open TauCeti.AlgebraicGeometry LineBundleClass Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones]
  {n : ℕ} (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray) (c : Fin n → ℂˣ)
  (hΦ : Φ.IsRegular)

local notation "X" => Φ.algebraicRealization
local notation "Y" => Sigma.fst (internalBlowupTower b s c)
local notation "T" => WithBoundary.toTower (Sigma.snd (internalBlowupTower b s c))
local notation "j" => WithBoundary.boundaryι (Sigma.snd (internalBlowupTower b s c))
local notation "p" => toBase T
local notation "base" => Φ.algebraicRealizationStructureMap
local notation "component" ρ:arg =>
  Iso.inv (Φ.rayDivisorSubschemeComplexIso hΦ ρ) ≫ Ray.boundaryComponentι ℂ ρ hΦ ≫
    Iso.hom (Φ.boundarySubschemeComplexIso inferInstance)
local notation "a" ρ:arg => ((component ρ) ≫ j)
local notation "Chars" => (Multiplicative (N →+ ℤ) →* ℂˣ)
local notation "eX" => Fan.finiteFanSchemeComplexIso Φ
local notation "eD" => Fan.boundarySubschemeComplexIso Φ inferInstance
local notation "tX" χ:arg => (Iso.symm eX ≪≫ Fan.torusTranslationIso ℂ Φ χ ≪≫ eX)
local notation "tD" χ:arg => (Iso.symm eD ≪≫ boundaryTranslation ℂ χ ≪≫ eD)
local notation "m" k:arg => LinearMap.toAddMonoidHom (b.detDualEquiv (Ray.primitiveGenerator (s k)))

/-- Automorphisms over the complex base of the ordered internal toric model that act
trivially on its Picard group and preserve the ideal of each strict ray divisor. -/
def internalBlowupPicardBoundaryAut : Subgroup (Aut Y) where
  carrier := {g | g.asIso.hom ≫ p ≫ base = p ≫ base ∧
    (∀ L, pullback g.asIso.hom L = L) ∧
    ∀ ρ, (strictTransform (Φ.rayBoundaryIdeal hΦ ρ) T).comap g.asIso.hom =
      strictTransform (Φ.rayBoundaryIdeal hΦ ρ) T}
  one_mem' := by simp [pullback_id]
  mul_mem' := by
    rintro g₁ g₂ ⟨h₁, hPic₁, hD₁⟩ ⟨h₂, hPic₂, hD₂⟩
    refine ⟨?_, fun L ↦ ?_, fun ρ ↦ ?_⟩
    · simp only [Aut.mul_asIso, Iso.trans_hom, Category.assoc, h₁, h₂]
    · simp only [Aut.mul_asIso, Iso.trans_hom, ← pullback_comp, hPic₁, hPic₂]
    · simp only [Aut.mul_asIso, Iso.trans_hom, comap_comp, hD₁, hD₂]
  inv_mem' := by
    rintro g ⟨h, hPic, hD⟩
    refine ⟨?_, fun L ↦ ?_, fun ρ ↦ ?_⟩
    · simpa only [Aut.inv_asIso, Iso.symm_hom, Iso.inv_hom_id_assoc] using
        (congrArg (fun q ↦ g.asIso.inv ≫ q) h).symm
    · simpa only [Aut.inv_asIso, Iso.symm_hom, pullback_comp,
        Iso.inv_hom_id, pullback_id] using (congrArg (pullback g.asIso.inv) (hPic L)).symm
    · simpa only [Aut.inv_asIso, Iso.symm_hom, ← comap_comp, Iso.inv_hom_id, comap_id] using
        (congrArg (fun I ↦ I.comap g.asIso.inv) (hD ρ)).symm

/-- Membership in the subgroup is tested by the structure morphism, Picard pullback, and
the strict-transform ideal sheaves. -/
@[simp]
theorem mem_internalBlowupPicardBoundaryAut (g : Aut Y) :
    g ∈ internalBlowupPicardBoundaryAut b s c hΦ ↔
      g.asIso.hom ≫ p ≫ base = p ≫ base ∧ (∀ L, pullback g.asIso.hom L = L) ∧
        ∀ ρ, (strictTransform (Φ.rayBoundaryIdeal hΦ ρ) T).comap g.asIso.hom =
          strictTransform (Φ.rayBoundaryIdeal hΦ ρ) T := (Iff.rfl)

/-- Membership in the boundary-fixing subgroup can be tested at the generic points
of the prime curves in the boundary. -/
theorem mem_internalBlowupPicardBoundaryAut_iff_fixes_boundary_primes (g : Aut Y) :
    g ∈ internalBlowupPicardBoundaryAut b s c hΦ ↔
      g.asIso.hom ≫ p ≫ base = p ≫ base ∧ (∀ L, pullback g.asIso.hom L = L) ∧
      ∀ y : CodimensionOnePoint Y, y.val ∈ (j).ker.support → g.asIso.hom y.val = y.val := by
  let I (ρ : Φ.Ray) := strictTransform (Φ.rayBoundaryIdeal hΦ ρ) T
  let f := g.asIso.hom
  have : IsNoetherian Y := (T).isNoetherian
  have hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  have : SmoothOfRelativeDimension 2 base :=
    hN ▸ Φ.smoothOfRelativeDimension_algebraicRealizationStructureMap hΦ
  have hCartier (ρ : Φ.Ray) : (I ρ).IsEffectiveCartier :=
    (isClosedPointTower_internalBlowupTower b s c).isEffectiveCartier_strictTransform base
      (Φ.isEffectiveCartier_rayBoundaryIdeal hΦ ρ)
  have hcover : ((j).ker.support : Set (Y : Scheme)) = ⋃ ρ, ((I ρ).support : Set (Y : Scheme)) :=
    support_ker_internalBlowupTower_boundaryι b s c hΦ
  let (ρ : Φ.Ray) : IsIntegral (I ρ).subscheme := by
    dsimp only [I]
    rw [← ker_boundaryComponentι_internalBlowupTower b s c hΦ ρ]
    exact IsIntegral.of_isIso (a ρ).toImage
  rw [mem_internalBlowupPicardBoundaryAut]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h y hy
    rw [← SetLike.mem_coe, hcover] at hy
    obtain ⟨ρ, hyρ⟩ := Set.mem_iUnion.mp hy
    have hfy : f y ∈ (I ρ).support := by
      have hy' : y.val ∈ ((I ρ).comap f).support := h ρ ▸ hyρ
      simpa only [← SetLike.mem_coe, support_comap, Closeds.coe_preimage, Set.mem_preimage]
        using hy'
    have hcodim := (coheight_eq_of_isOpenImmersion f (x := y.val)).trans y.property
    exact ((hCartier ρ).mem_support_iff_eq_subschemeι_genericPoint hcodim |>.mp hfy).trans
      ((hCartier ρ).mem_support_iff_eq_subschemeι_genericPoint y.property |>.mp hyρ).symm
  · intro h ρ
    have hrad : (I ρ).radical = I ρ := (I ρ).isReduced_subscheme_iff_radical_eq.mp inferInstance
    suffices h' : (I ρ).radical.comap g.asIso.hom = (I ρ).radical by
      simpa only [hrad] using h'
    apply (hCartier ρ).comap_radical_eq_of_fixes_components g.asIso
    intro y hy
    apply h y
    rw [← SetLike.mem_coe, hcover]
    exact Set.mem_iUnion.mpr ⟨ρ, hy⟩

private theorem map_ker_boundaryComponentι_toBase (ρ : Φ.Ray) :
    (a ρ).ker.map p = Φ.rayBoundaryIdeal hΦ ρ := by
  rw [map_ker, Category.assoc, WithBoundary.boundaryι_toBase,
    Φ.boundaryComponentι_comp_subschemeι_complexComparison hΦ, ker_subschemeι]

private theorem comap_rayBoundaryIdeal_of_isLift {e : X ≅ X} {g : Y ≅ Y}
    (hg : IsLift e T T g) (ρ : Φ.Ray) (hD : (a ρ).ker.comap g.hom = (a ρ).ker) :
    (Φ.rayBoundaryIdeal hΦ ρ).comap e.hom = Φ.rayBoundaryIdeal hΦ ρ := by
  have hmap : (a ρ).ker.map g.hom = (a ρ).ker := by
    calc
      _ = ((a ρ).ker.comap g.hom).map g.hom := congrArg (fun J ↦ J.map g.hom) hD.symm
      _ = _ := by rw [map_comap_of_isClosedImmersion ((a ρ).ker) g.hom,
        Scheme.Hom.ker_eq_bot_of_isIso g.hom, sup_bot_eq]
  have ht := congrArg (fun I : Scheme.IdealSheafData Y ↦ I.map p) hmap
  rw [← map_comp, hg.hom_toBase, map_comp, map_ker_boundaryComponentι_toBase] at ht
  exact (congrArg (fun I ↦ I.comap e.hom) ht.symm).trans
    (comap_map_of_isClosedImmersion _ _)

private theorem comap_ker_boundaryComponentι_of_translation {g : Y ≅ Y} (χ : Chars)
    (hg : j ≫ g.hom = (tD χ).hom ≫ j) (ρ : Φ.Ray) :
    (a ρ).ker.comap g.hom = (a ρ).ker := by
  let d := tD χ
  let t := tX χ
  let k := component ρ
  let I := Φ.rayBoundaryIdeal hΦ ρ
  let l := (Φ.boundaryIdeal inferInstance).subschemeι
  have hk : k ≫ l = I.subschemeι := Φ.boundaryComponentι_comp_subschemeι_complexComparison hΦ ρ
  have ht : I.map t.hom = I := by
    calc
      _ = (I.comap t.hom).map t.hom := congrArg (fun J ↦ J.map t.hom)
        (Φ.comap_rayBoundaryIdeal_conjugate_torusTranslation_hom hΦ χ ρ).symm
      _ = _ := by rw [map_comap_of_isClosedImmersion, Scheme.Hom.ker_eq_bot_of_isIso, sup_bot_eq]
  have hmap : k.ker.map d.hom = k.ker := by
    have h : (k.ker.map d.hom).map l = k.ker.map l := by
      rw [← map_comp, boundarySubschemeComplexIso_translation_comp_subschemeι,
        map_comp, map_ker, hk, ker_subschemeι]
      exact ht
    simpa only [comap_map_of_isClosedImmersion] using congrArg (fun J ↦ J.comap l) h
  have hfix : (a ρ ≫ g.hom).ker = (a ρ).ker := by
    change ((k ≫ j) ≫ g.hom).ker = (k ≫ j).ker
    rw [Category.assoc, hg, ← Category.assoc, ← map_ker (k ≫ d.hom) j,
      ← map_ker k d.hom, hmap, map_ker]
  exact (congrArg (fun I ↦ I.comap g.hom) hfix.symm).trans
    (Scheme.Hom.comap_ker_comp_of_isClosedImmersion _ _)

private theorem existsUnique_lift_fixed_centres (χ : Chars) (hχ : ∀ k, χ (ofAdd (m k)) = 1) :
    ∃! g : internalBlowupPicardBoundaryAut b s c hΦ,
      IsLift (tX χ) T T (g : Aut Y).asIso := by
  obtain ⟨g, ⟨hg, hb, hPic⟩, -⟩ := exists_unique_internal_blowup_torus_translation b s hΦ
    χ c c (fun k ↦ by simp [hχ k])
  have hOver : g.hom ≫ p ≫ base = p ≫ base := by
    exact hom_comp_internalBlowupTower_structureMap_of_isLift_torusTranslation b s c c χ hg
  have hPic' (L : LineBundleClass Y) : pullback g.hom L = L := by
    obtain ⟨x, hx⟩ := (internalBlowupPicardMarking b s c hΦ).surjective (Additive.ofMul L)
    simpa only [hx, toMul_ofMul] using hPic x
  refine ⟨⟨Aut.of g, ⟨hOver, hPic', fun ρ ↦
    by simpa only [ker_boundaryComponentι_internalBlowupTower] using
      comap_ker_boundaryComponentι_of_translation b s c hΦ χ hb ρ⟩⟩, hg, ?_⟩
  intro g' hg'
  exact Subtype.ext (Aut.ext (hg'.unique hg))

/-- An ordered lift of a torus translation from an internal blowup tower to itself
acts trivially on Picard classes and fixes each strict ray divisor. -/
theorem mem_internalBlowupPicardBoundaryAut_of_isLift_torusTranslation
    {χ : Chars} {g : Aut Y} (hg : IsLift (tX χ) T T g.asIso) :
    g ∈ internalBlowupPicardBoundaryAut b s c hΦ := by
  have hcentres := (exists_isLift_internalBlowupTower_torusTranslation_iff b s c c χ).mp
    ⟨g.asIso, hg⟩
  have hχ (k : Fin n) : χ (ofAdd (m k)) = 1 :=
    mul_left_cancel ((hcentres k).trans (mul_one (c k)).symm)
  obtain ⟨g', hg', -⟩ := existsUnique_lift_fixed_centres b s c hΦ χ hχ
  have he : g = g'.val := Aut.ext (hg.unique hg')
  exact he.symm ▸ g'.property

private theorem existsUnique_translation_of_internalBlowupAut (hc : Φ.IsComplete)
    (g : internalBlowupPicardBoundaryAut b s c hΦ) :
    ∃! χ : Chars, IsLift (tX χ) T T (g : Aut Y).asIso ∧
      ∀ k, χ (ofAdd (m k)) = 1 := by
  let H := isClosedPointTower_internalBlowupTower b s c
  have hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  have : SmoothOfRelativeDimension 2 base :=
    hN ▸ Φ.smoothOfRelativeDimension_algebraicRealizationStructureMap hΦ
  obtain ⟨e, ⟨he, hePic, heOver⟩, heUnique⟩ :=
    H.existsUnique_isLift_over_of_picard_trivial base (g : Aut Y).asIso g.property.2.1 g.property.1
  have : e.hom.IsOver (Spec (.of ℂ)) := ⟨heOver⟩
  obtain ⟨χ, rfl, hUniq⟩ :=
    Φ.existsUnique_torusTranslation_of_rayBoundaryIdeal_complexComparison hΦ hc e
    (fun ρ ↦ comap_rayBoundaryIdeal_of_isLift b s c hΦ he ρ (by
      simpa only [ker_boundaryComponentι_internalBlowupTower] using g.property.2.2 ρ))
  refine ⟨χ, ⟨he, fun k ↦ ?_⟩, ?_⟩
  · have hparam :=
      (exists_isLift_internalBlowupTower_torusTranslation_iff b s c c χ).mp ⟨_, he⟩ k
    exact mul_left_cancel (hparam.trans (mul_one (c k)).symm)
  · intro ψ hψ
    have : (tX ψ).hom.IsOver (Spec (.of ℂ)) :=
      inferInstanceAs ((Iso.inv eX ≫ (Φ.torusTranslationIso ℂ ψ).hom ≫ Iso.hom eX).IsOver _)
    exact hUniq ψ (heUnique _ ⟨hψ.1, Φ.pullback_conjugate_torusTranslation_hom ℂ hΦ ψ eX, by
      simpa only [algebraicRealization_over] using
        (HomIsOver.comp_over (f := (tX ψ).hom) (S := Spec (.of ℂ)))⟩)

private def detCharacterEquiv : N ≃+ (N →+ ℤ) :=
  (b.detDualEquiv.trans (addMonoidHomLequivInt ℤ).symm).toAddEquiv

local notation "Charge" => LinearMap.toAddMonoidHom (rayChargeMap s)
local notation "Stabilizer" => MonoidHom.ker
  (MonoidHom.compHom' (P := ℂˣ) (AddMonoidHom.toMultiplicative Charge))
local notation "translate" z:arg =>
  MonoidHom.comp z
    (MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.symm (detCharacterEquiv b))))

omit [Nonempty Φ.cones] in
private theorem mem_translationKernel_iff (z : Multiplicative N →* ℂˣ) :
    z ∈ Stabilizer ↔ ∀ k, z (ofAdd (s k).primitiveGenerator) = 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hz k
    have he : z.comp (AddMonoidHom.toMultiplicative Charge) = 1 := hz
    simpa only [MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicative,
      Function.comp_apply, toAdd_ofAdd, LinearMap.toAddMonoidHom_coe, rayChargeMap_single,
      MonoidHom.one_apply] using DFunLike.congr_fun he (ofAdd (Pi.single k 1))
  · intro hz
    apply MonoidHom.toAdditiveRight.injective
    apply AddMonoidHom.toIntLinearMap_injective
    apply (Pi.basisFun ℤ (Fin n)).ext
    intro k
    simp [Pi.basisFun_apply, hz]

omit [Nonempty Φ.cones] in
private theorem translate_mem_iff (z : Multiplicative N →* ℂˣ) :
    z ∈ Stabilizer ↔ ∀ k, (translate z) (ofAdd (m k)) = 1 := by
  rw [mem_translationKernel_iff]
  have hm (k : Fin n) : detCharacterEquiv b (s k).primitiveGenerator = m k := (rfl)
  have hval (k : Fin n) : (translate z) (ofAdd (m k)) = z (ofAdd (s k).primitiveGenerator) :=
    congrArg (fun v : N ↦ z (ofAdd v)) ((detCharacterEquiv b).symm_apply_eq.mpr (hm k).symm)
  simp only [hval]

private theorem existsUnique_lift_translation (z : Stabilizer) :
    ∃! g : internalBlowupPicardBoundaryAut b s c hΦ,
      IsLift (tX (translate z.val)) T T (g : Aut Y).asIso :=
  existsUnique_lift_fixed_centres b s c hΦ _ ((translate_mem_iff b s _).mp z.property)

private def liftTranslation : Stabilizer →* internalBlowupPicardBoundaryAut b s c hΦ where
  toFun z := (existsUnique_lift_translation b s c hΦ z).exists.choose
  map_one' := by
    apply (existsUnique_lift_translation b s c hΦ 1).unique
      (existsUnique_lift_translation b s c hΦ 1).exists.choose_spec
    simpa only [Subgroup.coe_one, MonoidHom.one_comp, torusTranslationIso_one, Iso.refl_trans,
      Iso.symm_self_id, Aut.one_asIso] using IsLift.refl T
  map_mul' z w := by
    apply (existsUnique_lift_translation b s c hΦ (z * w)).unique
      (existsUnique_lift_translation b s c hΦ (z * w)).exists.choose_spec
    simp only [Subgroup.coe_mul, Aut.mul_asIso, MonoidHom.mul_comp]
    rw [mul_comm (translate z.val)]
    have hcomp (χ ψ : Chars) : tX (χ * ψ) = tX χ ≪≫ tX ψ := by
      apply Iso.ext
      simp only [← Φ.torusTranslationIso_trans ℂ χ ψ, Iso.trans_hom, Iso.symm_hom,
        Category.assoc, Iso.hom_inv_id_assoc]
    rw [hcomp]
    exact (existsUnique_lift_translation b s c hΦ w).exists.choose_spec.trans
      (existsUnique_lift_translation b s c hΦ z).exists.choose_spec

private theorem liftTranslation_isLift (z : Stabilizer) :
    IsLift (tX (translate z.val)) T T
      ((liftTranslation b s c hΦ z : internalBlowupPicardBoundaryAut b s c hΦ) : Aut Y).asIso :=
  (existsUnique_lift_translation b s c hΦ z).exists.choose_spec

private theorem liftTranslation_bijective (hc : Φ.IsComplete) :
    Function.Bijective (liftTranslation b s c hΦ) := by
  constructor
  · intro z w h
    obtain ⟨χ, -, huniq⟩ :=
      existsUnique_translation_of_internalBlowupAut b s c hΦ hc (liftTranslation b s c hΦ z)
    have hz := huniq (translate z.val)
      ⟨liftTranslation_isLift b s c hΦ z, (translate_mem_iff b s _).mp z.property⟩
    have hw := huniq (translate w.val)
      ⟨h ▸ liftTranslation_isLift b s c hΦ w, (translate_mem_iff b s _).mp w.property⟩
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := (detCharacterEquiv b).symm.toMultiplicative.surjective x
    exact DFunLike.congr_fun (hz.trans hw.symm) y
  · intro g
    obtain ⟨χ, ⟨hχ, hcentres⟩, -⟩ := existsUnique_translation_of_internalBlowupAut b s c hΦ hc g
    let z := χ.comp (detCharacterEquiv b).toMultiplicative.toMonoidHom
    have hz : translate z = χ := by ext x; simp [z]
    have hmem : z ∈ Stabilizer := (translate_mem_iff b s _).mpr (hz.symm ▸ hcentres)
    refine ⟨⟨z, hmem⟩, (existsUnique_lift_translation b s c hΦ ⟨z, hmem⟩).unique
      (liftTranslation_isLift b s c hΦ ⟨z, hmem⟩) ?_⟩
    exact hz.symm ▸ hχ

private def chargeQuotientCharacterEquiv :
    Stabilizer ≃* (Multiplicative (N ⧸ (rayChargeMap s).range) →* ℂˣ) :=
  (MulEquiv.subgroupCongr (QPainleve.CharacterTorus.translationKernel_eq ℂ Charge)).trans
    (MonoidHom.domRestrictHomKerEquiv ℂˣ (AddMonoidHom.range Charge).toSubgroup)

/-- The character group of the quotient of the ray lattice by the charge image is
isomorphic to the group of Picard-trivial automorphisms of the ordered internal model
that fix every strict boundary divisor. The charge map may have any rank. -/
def internalBlowupPicardBoundaryAutMulEquiv (hc : Φ.IsComplete) :
    (Multiplicative (N ⧸ (rayChargeMap s).range) →* ℂˣ) ≃*
      internalBlowupPicardBoundaryAut b s c hΦ :=
  (chargeQuotientCharacterEquiv s).symm.trans
    (MulEquiv.ofBijective (liftTranslation b s c hΦ) (liftTranslation_bijective b s c hΦ hc))

/-- The automorphism attached to a quotient character is the ordered lift of its toric
translation, using the determinant to identify lattice vectors with torus exponents. -/
theorem internalBlowupPicardBoundaryAutMulEquiv_isLift (hc : Φ.IsComplete)
    (z : Multiplicative (N ⧸ (rayChargeMap s).range) →* ℂˣ) :
    IsLift
      (tX
        (z.comp ((Submodule.mkQ (rayChargeMap s).range).toAddMonoidHom.toMultiplicative.comp
          (b.detDualEquiv.trans (addMonoidHomLequivInt ℤ).symm).symm.toAddEquiv.toMultiplicative)))
      T T ((internalBlowupPicardBoundaryAutMulEquiv b s c hΦ hc z :
        internalBlowupPicardBoundaryAut b s c hΦ) : Aut Y).asIso := by
  exact liftTranslation_isLift b s c hΦ ((chargeQuotientCharacterEquiv s).symm z)

end TauCeti.Toric.Fan
