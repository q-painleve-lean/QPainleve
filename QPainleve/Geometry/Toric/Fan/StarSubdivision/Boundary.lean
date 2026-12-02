/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Class
public import QPainleve.AlgebraicGeometry.Blowup.StrictTransform.Basic
public import QPainleve.Geometry.Toric.BaseChange.Boundary.Subdivision
public import QPainleve.Geometry.Toric.Fan.StarSubdivision.Global

import QPainleve.AlgebraicGeometry.Blowup.Smooth
import QPainleve.AlgebraicGeometry.Blowup.StrictTransform.Reduced
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Integral
import QPainleve.AlgebraicGeometry.IdealSheaf.Integral
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField

/-!
# Boundary divisors under a toric point blowup

The new ray of a star subdivision at a two-dimensional cone cuts out the
exceptional Cartier divisor of the blowup at the cone's distinguished point.
The comparison also identifies the reduced toric boundary with the sum of the
scheme-theoretic strict transform and the exceptional divisor. These identifications
extend `exists_iso_blowup_starSubdivisionAlong` to the boundary ideal sheaves.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open _root_.AddMonoidAlgebra

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

section

variable (hΦ : Φ.IsRegular) (σ : Φ.cones) (h₀ : σ.val ≠ ⊥)

local notation "Ψ" => Φ.starSubdivisionAlong hΦ σ.property
local notation "hΨ" => Φ.isRegular_starSubdivisionAlong hΦ σ.property
local notation "ρ" => Φ.starSubdivisionAlongRay hΦ σ.property h₀
local notation "F" => Φ.starSubdivisionAlong_isSubdivision hΦ σ.property h₀
local notation "π" => FanHom.finiteFanSchemeHom k (IsSubdivision.toFanHom F)
local notation "s" => Φ.distinguishedSection (R := k) σ
local notation "I" => Scheme.Hom.ker s

private theorem newRay_le_centerCone : (ρ).toCone.val ≤ σ.val := by
  rw [coe_toCone_starSubdivisionAlongRay, Submodule.span_singleton_le_iff_mem]
  simpa only [starSubdivisionGenerator_none] using
    starSubdivisionGenerator_mem Φ.lattice
      (ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ.val) (Φ.isToricCone σ.property).fg)
      (Φ.isToricCone σ.property) none

private theorem pos_on_newRay_of_pos_on_ray (m : dualSemigroup Φ.lattice σ.val)
    (r : ToricRay σ.val) (hm : 0 < (m : N →+ ℤ) (primitiveGenerator Φ.lattice
      (Φ.isToricCone σ.property) r)) :
    0 < (m : N →+ ℤ) (ρ).primitiveGenerator := by
  have hnonneg := (mem_dualSemigroup Φ.lattice m).1 m.property
    (newRay_le_centerCone hΦ σ h₀ (ρ).primitiveGenerator_mem)
  rw [Φ.lattice.realCharacter_apply] at hnonneg
  have hnonneg' : 0 ≤ (m : N →+ ℤ) (ρ).primitiveGenerator := by exact_mod_cast hnonneg
  apply lt_of_le_of_ne hnonneg'
  intro hz
  let K := PointedCone.ofSubmodule (LinearMap.ker (Φ.lattice.realCharacter m))
  have hface : (σ.val ⊓ K).IsFaceOf σ.val :=
    PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup Φ.lattice m).1 m.property)
  have hle : (ρ).toCone.val ≤ σ.val ⊓ K := by
    rw [(ρ).toCone_eq_hull_primitiveGenerator, Submodule.span_singleton_le_iff_mem]
    refine ⟨newRay_le_centerCone hΦ σ h₀ (ρ).primitiveGenerator_mem, ?_⟩
    exact LinearMap.mem_ker.mpr (by rw [Φ.lattice.realCharacter_apply, ← hz, Int.cast_zero])
  have hleast : (F).toFanHom.leastCone (ρ).toCone.property ≤ σ.val ⊓ K := by
    apply (F).toFanHom.leastCone_le _ (Φ.mem_of_isFaceOf σ.property hface)
    rwa [IsSubdivision.toFanHom_realMap, PointedCone.map_id]
  have hc := (Φ.starSubdivisionAlongRay_le_iff_le_leastCone hΦ σ.property h₀ (ρ).toCone).mp le_rfl
  have hz' : Φ.lattice.realCharacter m (i (primitiveGenerator Φ.lattice
      (Φ.isToricCone σ.property) r)) = 0 :=
    LinearMap.mem_ker.mp ((hc.trans hleast (r.val.isFaceOf.le
      (primitiveGenerator_mem Φ.lattice (Φ.isToricCone σ.property) r))).2)
  rw [Φ.lattice.realCharacter_apply] at hz'
  exact hm.ne' (Int.cast_eq_zero.mp hz')

private theorem finiteFanSchemeHom_rayBoundaryChartPoint_starSubdivisionAlong
    (hfull : Nat.card (ToricRay σ.val) = Module.finrank ℤ N) :
    π ((Ψ).rayBoundaryChartPoint (R := k) hΨ ρ).val = s (IsLocalRing.closedPoint k) := by
  let C := (ρ).toCone
  let hC := (Ψ).isToricCone C.property
  let r := (ρ).toToricRay Ψ C le_rfl
  let hreg := isRegular_iff.1 hΨ _ C.property
  let x : PrimeSpectrum (affineChartRing k (Ψ).lattice C.val) :=
    (hreg.rayChartPoint (Ψ).lattice hC r k).val
  let hmaps : Set.MapsTo (F).toFanHom.realMap (C.val : Set V) (σ.val : Set V) := by
    rw [IsSubdivision.toFanHom_realMap]
    exact newRay_le_centerCone hΦ σ h₀
  rw [(Ψ).coe_rayBoundaryChartPoint, ← Scheme.Hom.comp_apply,
    (F).toFanHom.affineChartι_comp_finiteFanSchemeHom k C σ hmaps,
    Φ.distinguishedSection_def (R := k), Scheme.Hom.comp_apply,
    Scheme.Hom.comp_apply _ _ (show Spec (.of k) from IsLocalRing.closedPoint k)]
  refine congrArg (fun z : affineChart k Φ.lattice σ.val ↦ Φ.affineChartι k σ z) ?_
  rw [affineChartMap_def, Spec.map_apply, Spec.map_apply]
  let f := AddMonoidAlgebra.mapDomainAlgHom k k
    (dualSemigroupMap (Ψ).lattice Φ.lattice (F).toFanHom.latticeMap
      (F).toFanHom.realMap (F).toFanHom.map_lattice hmaps)
  let d := facePointAlgebraHom Φ.lattice (⊤ : σ.val.Face) k
  -- In the affine coordinate rings the two point maps contract prime ideals.
  change PrimeSpectrum.comap f.toRingHom x = PrimeSpectrum.comap d.toRingHom
    (IsLocalRing.closedPoint k)
  rw [PrimeSpectrum.ext_iff, PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal]
  simp only [IsLocalRing.closedPoint, IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
  have hd : Function.Surjective d.toRingHom := fun c ↦ ⟨algebraMap k _ c, d.commutes c⟩
  have hmax := RingHom.ker_isMaximal_of_surjective d.toRingHom hd
  refine (hmax.eq_of_le (PrimeSpectrum.comap f.toRingHom x).isPrime.ne_top ?_).symm
  dsimp only [d]
  let hσ := Φ.isToricCone σ.property
  rw [← iSup_rayChartIdeal_eq_ker_facePointAlgebraHom k Φ.lattice hσ
    (isRegular_iff.1 hΦ _ σ.property) hfull]
  refine iSup_le fun t ↦ (rayChartIdeal_le_iff Φ.lattice hσ t k _).mpr fun m hm ↦ ?_
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  let m' := dualSemigroupMap (Ψ).lattice Φ.lattice (F).toFanHom.latticeMap
    (F).toFanHom.realMap (F).toFanHom.map_lattice hmaps m
  have hsingle : f (single m 1) = single m' 1 :=
    AddMonoidAlgebra.mapDomain_single
  -- The subdivision leaves the lattice unchanged.
  have hchar := pos_on_newRay_of_pos_on_ray hΦ σ h₀ m t hm
  rw [show f.toRingHom (single m 1) = single m' 1 from hsingle, hreg.rayChartPoint_asIdeal,
    single_mem_rayChartIdeal_iff]
  right
  have hprim : primitiveGenerator (Ψ).lattice hC r = (ρ).primitiveGenerator :=
    (ρ).primitiveGenerator_def.symm
  simpa only [m', coe_dualSemigroupMap, IsSubdivision.toFanHom_latticeMap,
    AddMonoidHom.comp_id, hprim] using hchar

/-- In a regular rank-two fan, the new ray divisor of a star subdivision at a
two-dimensional cone is the schematic inverse image of the reduced distinguished point. -/
theorem comap_ker_distinguishedSection_eq_rayDivisorIdeal
    (hN : Module.finrank ℤ N = 2) (hc : Nat.card (ToricRay σ.val) = 2) :
    (I).comap π = (Ψ).rayDivisorIdeal k hΨ ρ := by
  obtain ⟨_, e, _, he, _⟩ := exists_iso_blowup_starSubdivisionAlong k hΦ σ hN hc
  let E := (I).comap (I).blowupToBase
  let q := (Ψ).rayBoundaryChartPoint (R := k) hΨ ρ
  let q' := CodimensionOnePoint.mapOfIsOpenImmersion e.hom q
  have : SmoothOfRelativeDimension 2 (Φ.finiteFanSchemeToSpec k) :=
    hN ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec (R := k) hΦ
  have : IsIntegral E.subscheme := by
    dsimp only [E]
    rw [(s).ker_eq_ker_fromSpecResidueField]
    exact (Φ.finiteFanSchemeToSpec k).isIntegral_exceptional_blowup_of_closedPoint
      (Φ.isClosed_singleton_distinguishedSection k σ)
  have : Nonempty Φ.cones := ⟨σ⟩
  have : IsLocallyNoetherian (I).blowup :=
    LocallyOfFiniteType.isLocallyNoetherian (I).blowupToBase
  have hq' : (q' : (I).blowup) ∈ E.support := by
    rw [← SetLike.mem_coe, support_comap, Closeds.coe_preimage, Set.mem_preimage]
    have hpoint := finiteFanSchemeHom_rayBoundaryChartPoint_starSubdivisionAlong k hΦ σ h₀
      (hc.trans hN.symm)
    rw [CodimensionOnePoint.coe_mapOfIsOpenImmersion, ← Scheme.Hom.comp_apply, he, hpoint]
    exact (s).range_subset_ker_support ⟨_, rfl⟩
  have hEcart := (I).isEffectiveCartier_comap_blowupToBase
  have hη := (hEcart.mem_support_iff_eq_subschemeι_genericPoint q'.property).mp hq'
  have hE : vanishingIdeal ⟨closure {(q' : (I).blowup)}, isClosed_closure⟩ = E := by
    rw [hη, E.vanishingIdeal_closure_subschemeι_genericPoint]
  rw [← he, comap_comp]
  change E.comap e.hom = _
  rw [← hE, CodimensionOnePoint.coe_mapOfIsOpenImmersion,
    comap_vanishingIdeal_closure_singleton_apply, (Ψ).rayDivisorIdeal_def k]

/-- The exceptional class of a single point blowup corresponds to the positive class
of the new ray divisor under the comparison over the toric projection. -/
theorem pullback_blowupExceptionalClass_starSubdivisionAlong
    (hN : Module.finrank ℤ N = 2) (hc : Nat.card (ToricRay σ.val) = 2)
    (e : (Ψ).finiteFanScheme k ≅ (I).blowup) (he : e.hom ≫ (I).blowupToBase = π) :
    LineBundleClass.pullback e.hom (I).blowupExceptionalClass =
      (LineBundleClass.mk ((Ψ).isEffectiveCartier_rayDivisorIdeal k hΨ ρ).toInvertibleSheaf)⁻¹ := by
  apply (I).pullback_blowupExceptionalClass_of_comap_eq e.hom
    ((Ψ).isEffectiveCartier_rayDivisorIdeal k hΨ ρ)
  rw [← comap_comp, he]
  exact comap_ker_distinguishedSection_eq_rayDivisorIdeal k hΦ σ h₀ hN hc

/-- The reduced boundary on the star subdivision at a two-dimensional cone is the
strict transform of the old boundary plus the exceptional divisor. The equality
uses the scheme-theoretic strict transform on the native point blowup. -/
theorem comap_strictTransform_mul_exceptional_eq_toricBoundaryIdeal
    (hN : Module.finrank ℤ N = 2) (hn : Nonempty (Ψ).cones)
    (e : (Ψ).finiteFanScheme k ≅ (I).blowup) (he : e.hom ≫ (I).blowupToBase = π) :
    let D := Φ.toricBoundaryIdeal k ⟨σ⟩
    (((I).blowupMap D.subschemeι).ker * (I).comap (I).blowupToBase).comap e.hom =
      (Ψ).toricBoundaryIdeal k hn := by
  let D := Φ.toricBoundaryIdeal k ⟨σ⟩
  have : IsReduced D.subscheme := Φ.isReduced_toricBoundary k ⟨σ⟩
  have : SmoothOfRelativeDimension 2 (Φ.finiteFanSchemeToSpec k) :=
    hN ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec (R := k) hΦ
  have : IsIntegral ((I).comap (I).blowupToBase).subscheme := by
    rw [(s).ker_eq_ker_fromSpecResidueField]
    exact (Φ.finiteFanSchemeToSpec k).isIntegral_exceptional_blowup_of_closedPoint
      (Φ.isClosed_singleton_distinguishedSection k σ)
  have hrad := radical_comap_blowupToBase_eq_ker_blowupMap_subschemeι_mul I D
    (Φ.toricBoundaryIdeal_le_ker_distinguishedSection k σ h₀)
  change (((I).blowupMap D.subschemeι).ker * (I).comap (I).blowupToBase).comap e.hom = _
  rw [← hrad]
  exact (F).radical_comap_toricBoundaryIdeal_of_iso k hn ⟨σ⟩ (I).blowupToBase e he

end

/-- Blowing up a transported distinguished center gives the star subdivision,
with the new ray divisor identifying the exceptional class. -/
theorem exists_iso_blowup_starSubdivisionAlong_of_comap_eq
    (hΦ : Φ.IsRegular) (σ : Φ.cones) (hN : Module.finrank ℤ N = 2)
    (hσ : Nat.card (ToricRay σ.val) = 2) {Y : Scheme}
    (e : Φ.finiteFanScheme k ≅ Y) (I : Y.IdealSheafData)
    (hI : I.comap e.hom = (Φ.distinguishedSection (R := k) σ).ker) :
    let Ω := Φ.starSubdivisionAlong hΦ σ.property
    let hΩ := Φ.isRegular_starSubdivisionAlong hΦ σ.property
    let h₀ := ne_bot_of_card_toricRay_eq_two hσ
    let F := Φ.starSubdivisionAlong_isSubdivision hΦ σ.property h₀
    let ρ := Φ.starSubdivisionAlongRay hΦ σ.property h₀
    ∃ g : Ω.finiteFanScheme k ≅ I.blowup,
      g.hom ≫ I.blowupToBase = F.toFanHom.finiteFanSchemeHom k ≫ e.hom ∧
      LineBundleClass.pullback g.hom I.blowupExceptionalClass =
        (LineBundleClass.mk (Ω.isEffectiveCartier_rayDivisorIdeal k hΩ ρ).toInvertibleSheaf)⁻¹ := by
  obtain ⟨_, d, _, hd, _⟩ := exists_iso_blowup_starSubdivisionAlong k hΦ σ hN hσ
  refine ⟨d ≪≫ blowupIso e hI.symm, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, blowupIso_hom_blowupToBase, ← Category.assoc, hd]
  · rw [Iso.trans_hom, ← LineBundleClass.pullback_comp,
      I.pullback_blowupExceptionalClass e hI]
    exact pullback_blowupExceptionalClass_starSubdivisionAlong k hΦ σ _ hN hσ d hd

end TauCeti.Toric.Fan
