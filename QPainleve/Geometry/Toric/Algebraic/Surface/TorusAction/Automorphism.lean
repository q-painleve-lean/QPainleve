/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.StrictTransform
public import QPainleve.Geometry.Toric.Algebraic.Surface.TorusAction.InternalBlowup

import QPainleve.AlgebraicGeometry.Blowup.Tower.Automorphism
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Component
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.GenericPoint
import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.Center.Alignment
import QPainleve.Geometry.Toric.Algebraic.BaseChange.Boundary.Automorphism
import QPainleve.Geometry.Toric.Algebraic.BaseChange.Translation.Picard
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

open AlgebraicGeometry CategoryTheory Multiplicative
open TauCeti.AlgebraicGeometry.BlowupTower
open TopologicalSpace
open TauCeti.AlgebraicGeometry LineBundleClass Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable (K : Type u) [Field K] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones]
  {n : ℕ} (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray) (c : Fin n → Kˣ)
  (hΦ : Φ.IsRegular)

local notation "X" => Φ.finiteFanScheme K
local notation "Y" => Sigma.fst (internalBlowupTower K b s c)
local notation "T" => WithBoundary.toTower (Sigma.snd (internalBlowupTower K b s c))
local notation "j" => WithBoundary.boundaryι (Sigma.snd (internalBlowupTower K b s c))
local notation "p" => toBase T
local notation "base" => Φ.finiteFanSchemeToSpec K
local notation "a" ρ:arg => (Ray.rayDivisorToBoundary K ρ ≫ j)
local notation "Chars" => (Multiplicative (N →+ ℤ) →* Kˣ)
local notation "m" k:arg => LinearMap.toAddMonoidHom (b.detDualEquiv (Ray.primitiveGenerator (s k)))

/-- Automorphisms over the coefficient field of the ordered internal toric model that act
trivially on its Picard group and preserve the ideal of each strict ray divisor. -/
def internalBlowupPicardBoundaryAut : Subgroup (Aut Y) where
  carrier := {g | g.asIso.hom ≫ p ≫ base = p ≫ base ∧
    (∀ L, pullback g.asIso.hom L = L) ∧
    ∀ ρ, (strictTransform (Φ.rayIdealSheaf K ρ) T).comap g.asIso.hom =
      strictTransform (Φ.rayIdealSheaf K ρ) T}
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

omit [Nonempty Φ.cones] in
/-- Membership in the subgroup is tested by the structure morphism, Picard pullback, and
the strict-transform ideal sheaves. -/
@[simp]
theorem mem_internalBlowupPicardBoundaryAut (g : Aut Y) :
    g ∈ internalBlowupPicardBoundaryAut K b s c ↔
      g.asIso.hom ≫ p ≫ base = p ≫ base ∧ (∀ L, pullback g.asIso.hom L = L) ∧
        ∀ ρ, (strictTransform (Φ.rayIdealSheaf K ρ) T).comap g.asIso.hom =
          strictTransform (Φ.rayIdealSheaf K ρ) T := (Iff.rfl)

include hΦ in
variable [PerfectField K] in
/-- Membership in the boundary-fixing subgroup can be tested at the generic points
of the prime curves in the boundary. -/
theorem mem_internalBlowupPicardBoundaryAut_iff_fixes_boundary_primes (g : Aut Y) :
    g ∈ internalBlowupPicardBoundaryAut K b s c ↔
      g.asIso.hom ≫ p ≫ base = p ≫ base ∧ (∀ L, pullback g.asIso.hom L = L) ∧
      ∀ y : CodimensionOnePoint Y, y.val ∈ (j).ker.support → g.asIso.hom y.val = y.val := by
  let I (ρ : Φ.Ray) := strictTransform (Φ.rayIdealSheaf K ρ) T
  let f := g.asIso.hom
  have : IsNoetherian Y := (T).isNoetherian
  have hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  have : SmoothOfRelativeDimension 2 base :=
    hN ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec K
  have hCartier (ρ : Φ.Ray) : (I ρ).IsEffectiveCartier :=
    (isClosedPointTower_internalBlowupTower K b s c).isEffectiveCartier_strictTransform base
      (Φ.isEffectiveCartier_rayIdealSheaf K hΦ ρ)
  have hcover : ((j).ker.support : Set (Y : Scheme)) = ⋃ ρ, ((I ρ).support : Set (Y : Scheme)) :=
    support_ker_internalBlowupTower_boundaryι K b s c
  let (ρ : Φ.Ray) : IsIntegral (I ρ).subscheme := by
    dsimp only [I]
    rw [internalBlowupTower_eq_alongBoundary]
    exact isIntegral_strictTransform_rayBoundaryIdeal K _ ρ
      (fun k ↦ (s k).isEffectiveCartier_comap_internalCenter K b (c k) ρ)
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

omit [Nonempty Φ.cones] in
private theorem map_ker_rayDivisorToBoundary_toBase (ρ : Φ.Ray) :
    (a ρ).ker.map p = Φ.rayIdealSheaf K ρ := by
  rw [map_ker, Category.assoc, WithBoundary.boundaryι_toBase, Ray.rayDivisorToBoundary_subschemeι,
    ker_subschemeι]

omit [Nonempty Φ.cones] in
private theorem comap_rayBoundaryIdeal_of_isLift {e : X ≅ X} {g : Y ≅ Y}
    (hg : IsLift e T T g) (ρ : Φ.Ray) (hD : (a ρ).ker.comap g.hom = (a ρ).ker) :
    (Φ.rayIdealSheaf K ρ).comap e.hom = Φ.rayIdealSheaf K ρ := by
  have hmap : (a ρ).ker.map g.hom = (a ρ).ker := by
    calc
      _ = ((a ρ).ker.comap g.hom).map g.hom := congrArg (fun J ↦ J.map g.hom) hD.symm
      _ = _ := by rw [map_comap_of_isClosedImmersion ((a ρ).ker) g.hom,
        Scheme.Hom.ker_eq_bot_of_isIso g.hom, sup_bot_eq]
  have ht := congrArg (fun I : Scheme.IdealSheafData Y ↦ I.map p) hmap
  rw [← map_comp, hg.hom_toBase, map_comp, map_ker_rayDivisorToBoundary_toBase] at ht
  exact (congrArg (fun I ↦ I.comap e.hom) ht.symm).trans
    (comap_map_of_isClosedImmersion_comp _ _)

omit [Nonempty Φ.cones] in
private theorem comap_ker_rayDivisorToBoundary_of_translation {g : Y ≅ Y} (χ : Chars)
    (hg : j ≫ g.hom = (boundaryTranslation K χ).hom ≫ j) (ρ : Φ.Ray) :
    (a ρ).ker.comap g.hom = (a ρ).ker := by
  let d := boundaryTranslation (Φ := Φ) K χ
  let t := Φ.torusTranslationIso K χ
  let k := ρ.rayDivisorToBoundary K
  let I := Φ.rayIdealSheaf K ρ
  let l := (Φ.boundaryIdealSheaf K).subschemeι
  have hk : k ≫ l = I.subschemeι := ρ.rayDivisorToBoundary_subschemeι K
  have ht : I.map t.hom = I := by
    calc
      _ = (I.comap t.hom).map t.hom :=
        congrArg (fun J ↦ J.map t.hom) (Φ.comap_rayIdealSheaf_torusTranslationIso_hom K χ ρ).symm
      _ = _ := by rw [map_comap_of_isClosedImmersion, Scheme.Hom.ker_eq_bot_of_isIso, sup_bot_eq]
  have hmap : k.ker.map d.hom = k.ker := by
    have h : (k.ker.map d.hom).map l = k.ker.map l := by
      rw [← map_comp, boundaryTranslation_hom_subschemeι, map_comp, map_ker, hk, ker_subschemeι]
      exact ht
    simpa only [comap_map_of_isClosedImmersion_comp] using congrArg (fun J ↦ J.comap l) h
  have hfix : (a ρ ≫ g.hom).ker = (a ρ).ker := by
    rw [Category.assoc, hg, ← Category.assoc, ← map_ker, ← map_ker, ← map_ker, hmap]
  exact (congrArg (fun I ↦ I.comap g.hom) hfix.symm).trans
    (Scheme.Hom.comap_ker_comp_of_isClosedImmersion _ _)

variable [PerfectField K]

omit [PerfectField K] in
include hΦ in
private theorem existsUnique_lift_fixed_centres (χ : Chars) (hχ : ∀ k, χ (ofAdd (m k)) = 1) :
    ∃! g : internalBlowupPicardBoundaryAut K b s c,
      IsLift (Φ.torusTranslationIso K χ) T T (g : Aut Y).asIso := by
  obtain ⟨g, ⟨hg, hb, hPic⟩, -⟩ := exists_unique_internal_blowup_torus_translation K b s hΦ
    χ c c (fun k ↦ by simp [hχ k])
  have hOver : g.hom ≫ p ≫ base = p ≫ base := by
    exact hom_comp_internalBlowupTower_structureMap_of_isLift_torusTranslation K b s c c χ hg
  have hPic' (L : LineBundleClass Y) : pullback g.hom L = L := by
    obtain ⟨x, hx⟩ := (internalBlowupPicardMarking K b s c hΦ).surjective (Additive.ofMul L)
    simpa only [hx, toMul_ofMul] using hPic x
  refine ⟨⟨Aut.of g, ⟨hOver, hPic', fun ρ ↦
    by simpa only [ker_rayDivisorToBoundary_internalBlowupTower] using
      comap_ker_rayDivisorToBoundary_of_translation K b s c χ hb ρ⟩⟩, hg, ?_⟩
  intro g' hg'
  exact Subtype.ext (Aut.ext (hg'.unique hg))

omit [PerfectField K] in
include hΦ in
/-- An ordered lift of a torus translation from an internal blowup tower to itself
acts trivially on Picard classes and fixes each strict ray divisor. -/
theorem mem_internalBlowupPicardBoundaryAut_of_isLift_torusTranslation
    {χ : Chars} {g : Aut Y} (hg : IsLift (Φ.torusTranslationIso K χ) T T g.asIso) :
    g ∈ internalBlowupPicardBoundaryAut K b s c := by
  have hcentres := (exists_isLift_internalBlowupTower_torusTranslation_iff K b s c c χ).mp
    ⟨g.asIso, hg⟩
  have hχ (k : Fin n) : χ (ofAdd (m k)) = 1 :=
    mul_left_cancel ((hcentres k).trans (mul_one (c k)).symm)
  obtain ⟨g', hg', -⟩ := existsUnique_lift_fixed_centres K b s c hΦ χ hχ
  have he : g = g'.val := Aut.ext (hg.unique hg')
  exact he.symm ▸ g'.property

include hΦ in
private theorem existsUnique_translation_of_internalBlowupAut (hc : Φ.IsComplete)
    (g : internalBlowupPicardBoundaryAut K b s c) :
    ∃! χ : Chars, IsLift (Φ.torusTranslationIso K χ) T T (g : Aut Y).asIso ∧
      ∀ k, χ (ofAdd (m k)) = 1 := by
  let H := isClosedPointTower_internalBlowupTower K b s c
  have hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  have : SmoothOfRelativeDimension 2 base :=
    hN ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec K
  obtain ⟨e, ⟨he, hePic, heOver⟩, heUnique⟩ :=
    H.existsUnique_isLift_over_of_picard_trivial base (g : Aut Y).asIso g.property.2.1 g.property.1
  have : e.hom.IsOver (Spec (.of K)) := ⟨by simpa only [Φ.finiteFanScheme_over K] using heOver⟩
  obtain ⟨χ, rfl, hUniq⟩ := Φ.existsUnique_torusTranslation_of_comap_rayBoundaryIdeal_eq K hc e
    (fun ρ ↦ comap_rayBoundaryIdeal_of_isLift K b s c he ρ (by
      simpa only [ker_rayDivisorToBoundary_internalBlowupTower] using g.property.2.2 ρ))
  refine ⟨χ, ⟨he, fun k ↦ ?_⟩, ?_⟩
  · have hparam :=
      (exists_isLift_internalBlowupTower_torusTranslation_iff K b s c c χ).mp ⟨_, he⟩ k
    exact mul_left_cancel (hparam.trans (mul_one (c k)).symm)
  · intro ψ hψ
    exact hUniq ψ (heUnique _ ⟨hψ.1, Φ.pullback_torusTranslation_hom K hΦ ψ, by
      simpa only [Φ.finiteFanScheme_over K] using
        (HomIsOver.comp_over (f := (Φ.torusTranslationIso K ψ).hom) (S := Spec (.of K)))⟩)

private def detCharacterEquiv : N ≃+ (N →+ ℤ) :=
  (b.detDualEquiv.trans (addMonoidHomLequivInt ℤ).symm).toAddEquiv

local notation "Charge" => LinearMap.toAddMonoidHom (rayChargeMap s)
local notation "Stabilizer" => MonoidHom.ker
  (MonoidHom.compHom' (P := Kˣ) (AddMonoidHom.toMultiplicative Charge))
local notation "translate" z:arg =>
  MonoidHom.comp z
    (MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.symm (detCharacterEquiv b))))

omit [Nonempty Φ.cones] [PerfectField K] in
private theorem mem_translationKernel_iff (z : Multiplicative N →* Kˣ) :
    z ∈ Stabilizer ↔ ∀ k, z (ofAdd (s k).primitiveGenerator) = 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hz k
    have he : z.comp (AddMonoidHom.toMultiplicative Charge) = 1 := hz
    simpa only [MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicative,
      Function.comp_apply, toAdd_ofAdd, LinearMap.toAddMonoidHom_coe, rayChargeMap_single,
      one_apply] using DFunLike.congr_fun he (ofAdd (Pi.single k 1))
  · intro hz
    apply MonoidHom.toAdditiveRight.injective
    apply AddMonoidHom.toIntLinearMap_injective
    apply (Pi.basisFun ℤ (Fin n)).ext
    intro k
    simp [Pi.basisFun_apply, hz]

omit [Nonempty Φ.cones] [PerfectField K] in
private theorem translate_mem_iff (z : Multiplicative N →* Kˣ) :
    z ∈ Stabilizer ↔ ∀ k, (translate z) (ofAdd (m k)) = 1 := by
  rw [mem_translationKernel_iff]
  have hm (k : Fin n) : detCharacterEquiv b (s k).primitiveGenerator = m k := (rfl)
  have hval (k : Fin n) : (translate z) (ofAdd (m k)) = z (ofAdd (s k).primitiveGenerator) :=
    congrArg (fun v : N ↦ z (ofAdd v)) ((detCharacterEquiv b).symm_apply_eq.mpr (hm k).symm)
  simp only [hval]

omit [PerfectField K] in
include hΦ in
private theorem existsUnique_lift_translation (z : Stabilizer) :
    ∃! g : internalBlowupPicardBoundaryAut K b s c,
      IsLift (Φ.torusTranslationIso K (translate z.val)) T T (g : Aut Y).asIso :=
  existsUnique_lift_fixed_centres K b s c hΦ _ ((translate_mem_iff K b s _).mp z.property)

private def liftTranslation : Stabilizer →* internalBlowupPicardBoundaryAut K b s c where
  toFun z := (existsUnique_lift_translation K b s c hΦ z).exists.choose
  map_one' := by
    apply (existsUnique_lift_translation K b s c hΦ 1).unique
      (existsUnique_lift_translation K b s c hΦ 1).exists.choose_spec
    simpa only [Subgroup.coe_one, MonoidHom.one_comp, torusTranslationIso_one, Aut.one_asIso]
      using IsLift.refl T
  map_mul' z w := by
    apply (existsUnique_lift_translation K b s c hΦ (z * w)).unique
      (existsUnique_lift_translation K b s c hΦ (z * w)).exists.choose_spec
    simp only [Subgroup.coe_mul, Aut.mul_asIso, MonoidHom.mul_comp]
    rw [mul_comm (translate z.val), ← torusTranslationIso_trans]
    exact (existsUnique_lift_translation K b s c hΦ w).exists.choose_spec.trans
      (existsUnique_lift_translation K b s c hΦ z).exists.choose_spec

omit [PerfectField K] in
private theorem liftTranslation_isLift (z : Stabilizer) :
    IsLift (Φ.torusTranslationIso K (translate z.val)) T T
      ((liftTranslation K b s c hΦ z : internalBlowupPicardBoundaryAut K b s c) : Aut Y).asIso :=
  (existsUnique_lift_translation K b s c hΦ z).exists.choose_spec

private theorem liftTranslation_bijective (hc : Φ.IsComplete) :
    Function.Bijective (liftTranslation K b s c hΦ) := by
  constructor
  · intro z w h
    obtain ⟨χ, -, huniq⟩ :=
      existsUnique_translation_of_internalBlowupAut K b s c hΦ hc (liftTranslation K b s c hΦ z)
    have hz := huniq (translate z.val)
      ⟨liftTranslation_isLift K b s c hΦ z, (translate_mem_iff K b s _).mp z.property⟩
    have hw := huniq (translate w.val)
      ⟨h ▸ liftTranslation_isLift K b s c hΦ w, (translate_mem_iff K b s _).mp w.property⟩
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := (detCharacterEquiv b).symm.toMultiplicative.surjective x
    exact DFunLike.congr_fun (hz.trans hw.symm) y
  · intro g
    obtain ⟨χ, ⟨hχ, hcentres⟩, -⟩ := existsUnique_translation_of_internalBlowupAut K b s c hΦ hc g
    let z := χ.comp (detCharacterEquiv b).toMultiplicative.toMonoidHom
    have hz : translate z = χ := by ext x; simp [z]
    have hmem : z ∈ Stabilizer := (translate_mem_iff K b s _).mpr (hz.symm ▸ hcentres)
    refine ⟨⟨z, hmem⟩, (existsUnique_lift_translation K b s c hΦ ⟨z, hmem⟩).unique
      (liftTranslation_isLift K b s c hΦ ⟨z, hmem⟩) ?_⟩
    exact hz.symm ▸ hχ

private def chargeQuotientCharacterEquiv :
    Stabilizer ≃* (Multiplicative (N ⧸ (rayChargeMap s).range) →* Kˣ) :=
  (MulEquiv.subgroupCongr (QPainleve.CharacterTorus.translationKernel_eq Kˣ Charge)).trans
    (MonoidHom.domRestrictHomKerEquiv Kˣ (AddMonoidHom.range Charge).toSubgroup)

/-- The character group of the quotient of the ray lattice by the charge image is
isomorphic to the group of Picard-trivial automorphisms of the ordered internal model
that fix every strict boundary divisor. The charge map may have any rank. -/
def internalBlowupPicardBoundaryAutMulEquiv (hc : Φ.IsComplete) :
    (Multiplicative (N ⧸ (rayChargeMap s).range) →* Kˣ) ≃*
      internalBlowupPicardBoundaryAut K b s c :=
  (chargeQuotientCharacterEquiv K s).symm.trans
    (MulEquiv.ofBijective (liftTranslation K b s c hΦ) (liftTranslation_bijective K b s c hΦ hc))

/-- The automorphism attached to a quotient character is the ordered lift of its toric
translation, using the determinant to identify lattice vectors with torus exponents. -/
theorem internalBlowupPicardBoundaryAutMulEquiv_isLift (hc : Φ.IsComplete)
    (z : Multiplicative (N ⧸ (rayChargeMap s).range) →* Kˣ) :
    IsLift
      (Φ.torusTranslationIso K
        (z.comp ((Submodule.mkQ (rayChargeMap s).range).toAddMonoidHom.toMultiplicative.comp
          (b.detDualEquiv.trans (addMonoidHomLequivInt ℤ).symm).symm.toAddEquiv.toMultiplicative)))
      T T ((internalBlowupPicardBoundaryAutMulEquiv K b s c hΦ hc z :
        internalBlowupPicardBoundaryAut K b s c) : Aut Y).asIso := by
  exact liftTranslation_isLift K b s c hΦ ((chargeQuotientCharacterEquiv K s).symm z)

end TauCeti.Toric.Fan
