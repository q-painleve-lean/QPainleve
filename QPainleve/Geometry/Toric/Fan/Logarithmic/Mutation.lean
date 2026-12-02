/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Logarithmic.Morphism
public import QPainleve.Geometry.Toric.Fan.Mutation.Subdivision

import QPainleve.AlgebraicGeometry.RationalMap.Composition.Basic

/-!
# Specified elementary transformations of logarithmic models

When a logarithmic morphism resolves an elementary transformation, its ordered
internal blowup model over a subdivision resolves the refined transformation.
The first occurrence of the pivot in the ordered centers is determined, and the
two projections from the internal model recover the specified morphisms.
This compares an elementary transformation in the factorization of
[Lutz, Theorem 8.4][HKL] with the ordered blowup model of its source morphism.

[HKL]: https://arxiv.org/pdf/2005.05010v3#page=68
-/

public section

open AlgebraicGeometry CategoryTheory PointedCone QPainleve QPainleve.BlowupTower
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} (b : Module.Basis (Fin 2) ℤ N)
  (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (ρ : Φ.Ray)
  (hOpp : hull ℝ {i (-ρ.primitiveGenerator)} ∈ Φ.cones) (c : ℂˣ)

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "X[" Δ "]" => Fan.algebraicRealization Δ
local notation "π[" H "]" => FanHom.algebraicMap (IsSubdivision.toFanHom H)
local notation "rankTwo" => Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2)
local notation "D" => Φ.boundaryIdeal hc.nonempty_cones
local notation "M[" Δ "," r "," h "]" =>
  Fan.mutationFan Δ b (Ray.primitiveGenerator_ne_zero r) (Ray.hull_primitiveGenerator_mem r) h
local notation "ν[" Δ "," r "," h "]" =>
  Scheme.PartialMap.toRationalMap (Fan.mutationPartialMap ℂ Δ b (c : ℂ)
    (Ray.primitiveGenerator_ne_zero r) (Ray.hull_primitiveGenerator_mem r) h)
local notation "μ[" Δ "," r "," h "]" =>
  Scheme.RationalMap.isoCongr ν[Δ,r,h] (Fan.finiteFanSchemeComplexIso Δ)
    (Fan.finiteFanSchemeComplexIso M[Δ,r,h])

include hΦ in
/-- A specified resolution on an ordered model over a subdivision lifts to a
resolution of the mutation on the refined fan. The projections commute with the
fan scheme comparisons and the first pivot keeps its label. -/
theorem IsSubdivision.exists_internalBlowupTower_mutation_resolution
    {Ω : Fan i} [Nonempty Φ.cones] [Nonempty Ω.cones] (H : Ω.IsSubdivision Φ)
    (hΩ : Ω.IsRegular) {n : ℕ} (a : Fin n → Ω.Ray) (u : Fin n → ℂˣ)
    (r : (Ω.internalBlowupTower b a u).1 ⟶ X[M[Φ,ρ,hOpp]]) :
    let A := Ω.internalBlowupTower b a u
    letI := isIntegral_internalBlowupTower b a u hΩ
    letI := isModification_internalBlowupTower_toBase b a u hΩ
    (A.2.toTower.toBase ≫ π[H]).toRationalMap.comp μ[Φ,ρ,hOpp] = r.toRationalMap →
    let σ := H.liftRay ρ
    let hOpp' := H.hull_neg_primitiveGenerator_liftRay_mem ρ hOpp
    let Hμ := H.mutation b (H.primitiveGenerator_liftRay ρ)
      ρ.primitiveGenerator_ne_zero σ.primitiveGenerator_ne_zero
      ρ.hull_primitiveGenerator_mem hOpp σ.hull_primitiveGenerator_mem hOpp'
    ∃ (q : A.1 ⟶ X[M[Ω,σ,hOpp']]),
      A.2.toTower.toBase.toRationalMap.comp μ[Ω,σ,hOpp'] = q.toRationalMap ∧
      q ≫ π[Hμ] = r ∧ ∃ k : Fin n, a k = σ ∧ u k = c ∧ ∀ j < k, (a j, u j) ≠ (σ, c) := by
  intro A hres₀ σ hOpp' Hμ
  let p := A.2.toTower.toBase
  let := isIntegral_internalBlowupTower b a u hΩ
  let := isModification_internalBlowupTower_toBase b a u hΩ
  let M := alongBoundary (Ω.toricBoundaryIdeal ℂ inferInstance).subschemeι
    (fun j ↦ (a j).internalCenter b (u j))
  obtain ⟨g, hg, -⟩ := Ω.exists_isLift_internalBlowupTower_complexComparison b a u
  have hgπ : g.hom ≫ p = M.2.toTower.toBase ≫ Ω.finiteFanSchemeComplexIso.hom := hg.hom_toBase
  have hp : p = g.inv ≫ M.2.toTower.toBase ≫ Ω.finiteFanSchemeComplexIso.hom := by
    simpa only [Iso.inv_hom_id_assoc, Category.assoc] using congrArg (g.inv ≫ ·) hgπ
  let : Nonempty (M[Φ,ρ,hOpp]).cones := ⟨Φ.mutationFanConeEquiv b _ _ hOpp ρ.toCone⟩
  let : Nonempty (M[Ω,σ,hOpp']).cones := ⟨Ω.mutationFanConeEquiv b _ _ hOpp' σ.toCone⟩
  have : IsIntegral M.1 := Ω.isIntegral_alongBoundary_internalCenter b a u hΩ
  have : IsModification M.2.toTower.toBase :=
    Ω.isModification_toBase_alongBoundary_internalCenter b a u hΩ
  have hres : (g.hom ≫ p ≫ π[H]).toRationalMap.comp μ[Φ,ρ,hOpp] =
      (g.hom ≫ r).toRationalMap := by
    have h := congrArg (g.hom.toRationalMap.comp ·) hres₀
    simpa only [p, ← Scheme.RationalMap.comp_assoc, Scheme.RationalMap.comp_toRationalMap,
      Scheme.Hom.toRationalMap_compHom] using h
  have hresn := (Scheme.RationalMap.comp_isoCongr_eq_toRationalMap_iff
    ν[Φ,ρ,hOpp] Φ.finiteFanSchemeComplexIso (M[Φ,ρ,hOpp]).finiteFanSchemeComplexIso
    (g.hom ≫ p ≫ π[H]) (g.hom ≫ r)).mp hres
  have hgπ' : (g.hom ≫ p ≫ π[H]) ≫ Φ.finiteFanSchemeComplexIso.inv =
      M.2.toTower.toBase ≫ H.toFanHom.finiteFanSchemeHom ℂ := by
    calc
      _ = (g.hom ≫ p) ≫ π[H] ≫ Φ.finiteFanSchemeComplexIso.inv := by
        simp only [Category.assoc]
      _ = _ := by
        rw [← H.toFanHom.finiteFanSchemeComplexIso_inv_comp_finiteFanSchemeHom, hgπ]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
  obtain ⟨q, ⟨hq, hproj⟩, -⟩ := H.existsUnique_mutation_resolution ℂ b ρ hOpp c
    (Ω.isClosedPointTower_alongBoundary_internalCenter b a u) hΦ hΩ _ (by
      simpa only [hgπ', Category.assoc] using hresn)
  let q' := g.inv ≫ q ≫ (M[Ω,σ,hOpp']).finiteFanSchemeComplexIso.hom
  have hproj' : q' ≫ π[Hμ] = r := by
    apply (cancel_mono (M[Φ,ρ,hOpp]).finiteFanSchemeComplexIso.inv).mp
    simpa only [q', Category.assoc,
      ← Hμ.toFanHom.finiteFanSchemeComplexIso_inv_comp_finiteFanSchemeHom,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc] using congrArg (g.inv ≫ ·) hproj
  have hq' := (Scheme.RationalMap.comp_isoCongr_eq_toRationalMap_iff ν[Ω,σ,hOpp']
    Ω.finiteFanSchemeComplexIso (M[Ω,σ,hOpp']).finiteFanSchemeComplexIso p q').mpr (by
      have h := congrArg (g.inv.toRationalMap.comp ·) hq
      simpa only [hp, q', Category.assoc, Iso.hom_inv_id, Category.comp_id,
        ← Scheme.RationalMap.comp_assoc, Scheme.RationalMap.comp_toRationalMap,
        Scheme.Hom.toRationalMap_compHom] using h)
  exact ⟨q', hq', hproj',
    σ.exists_first_internalBlowupTower_center_of_resolves ℂ b hOpp' c a u q hq⟩

variable {Z : Scheme} [Z.Over S] [IsIntegral Z] [Z.IsProjectiveOver ℂ]
  [SmoothOfRelativeDimension 2 (Z ↘ S)] {f : Z ⟶ X[Φ]} [f.IsOver S] [IsDominant f]
  {P : Z.IdealSheafData}

/-- Suppose the specified logarithmic morphism `f` resolves a toric elementary
transformation and `r` represents its composite. In the normalized ordered internal
model of `f`, the pivot occurs on the lift of its original ray with the original
binomial parameter. The refined mutation is resolved on that same model and its
projection to the coarse target recovers `r` on the entire model. -/
theorem exists_toric_internal_mutation_factorization_of_pullbackTopFormDivisor
    (hf : Scheme.BirationalOver f (𝟙 X[Φ])) (hP : P.IsEffectiveCartier)
    (r : Z ⟶ X[M[Φ,ρ,hOpp]])
    (hr : letI : Nonempty Φ.cones := hc.nonempty_cones
      f.toRationalMap.comp μ[Φ,ρ,hOpp] = r.toRationalMap) :
    letI : Nonempty Φ.cones := hc.nonempty_cones
    letI : SmoothOfRelativeDimension 2 (X[Φ] ↘ S) :=
      rankTwo ▸ Φ.smoothOfRelativeDimension_algebraicRealizationStructureMap hΦ
    let hD := Φ.isEffectiveCartier_boundaryIdeal hΦ hc.nonempty_cones
    ∀ (ω : hD.toInvertibleSheaf ≅ canonicalBundle ℂ X[Φ] 2)
      (hTotal : ((D).comap f).IsEffectiveCartier)
      (hRam : letI := SmoothOfRelativeDimension.smooth 2 (Z ↘ S)
        (ramificationIdealSheaf ℂ f).IsEffectiveCartier),
      pullbackTopFormDivisor ℂ f 2 hD ω hTotal hRam = -hP.toCartierDivisor →
    ∃ (Ω : Fan i) (hΩ : Ω.IsRegular) (H : Ω.IsSubdivision Φ),
      let σ := H.liftRay ρ
      let hOpp' := H.hull_neg_primitiveGenerator_liftRay_mem ρ hOpp
      let Hμ := H.mutation b (H.primitiveGenerator_liftRay ρ)
        ρ.primitiveGenerator_ne_zero σ.primitiveGenerator_ne_zero
        ρ.hull_primitiveGenerator_mem hOpp σ.hull_primitiveGenerator_mem hOpp'
      letI : Nonempty Ω.cones := H.nonempty_cones_of_nonempty hc.nonempty_cones
      ∃ (n : ℕ) (a : Fin n → Ω.Ray) (u : Fin n → ℂˣ),
        let A := Ω.internalBlowupTower b a u
        letI : IsIntegral A.1 := isIntegral_internalBlowupTower b a u hΩ
        letI : IsModification A.2.toTower.toBase :=
          isModification_internalBlowupTower_toBase b a u hΩ
        ∃ (e : A.1 ≅ Z) (q : A.1 ⟶ X[M[Ω,σ,hOpp']]),
          e.hom ≫ f = A.2.toTower.toBase ≫ π[H] ∧
          e.hom ≫ r = q ≫ π[Hμ] ∧
          P.comap e.hom = A.2.boundaryι.ker ∧
          A.2.toTower.toBase.toRationalMap.comp μ[Ω,σ,hOpp'] = q.toRationalMap ∧
          ∃ k : Fin n, a k = σ ∧ u k = c ∧ ∀ j < k, (a j, u j) ≠ (σ, c) := by
  intro hD ω hTotal hRam hdiv
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : SmoothOfRelativeDimension 2 (X[Φ] ↘ S) :=
    rankTwo ▸ Φ.smoothOfRelativeDimension_algebraicRealizationStructureMap hΦ
  obtain ⟨Ω, hΩ, H, n, a, u, e, he, hboundary⟩ :=
    exists_toric_internal_factorization_of_pullbackTopFormDivisor b hΦ hc hf hP ω hTotal hRam hdiv
  let σ := H.liftRay ρ
  let hOpp' := H.hull_neg_primitiveGenerator_liftRay_mem ρ hOpp
  let : Nonempty Ω.cones := H.nonempty_cones_of_nonempty hc.nonempty_cones
  let A := Ω.internalBlowupTower b a u
  let := isIntegral_internalBlowupTower b a u hΩ
  let := isModification_internalBlowupTower_toBase b a u hΩ
  have hres : (A.2.toTower.toBase ≫ π[H]).toRationalMap.comp μ[Φ,ρ,hOpp] =
      (e.hom ≫ r).toRationalMap := by
    simp only [A, ← he, ← Scheme.RationalMap.comp_toRationalMap,
      ← Scheme.Hom.toRationalMap_compHom, Scheme.RationalMap.comp_assoc, hr]
  obtain ⟨q, hq, hproj, hfirst⟩ :=
    IsSubdivision.exists_internalBlowupTower_mutation_resolution b hΦ ρ hOpp c H hΩ a u
      (e.hom ≫ r) hres
  exact ⟨Ω, hΩ, H, n, a, u, e, q, he, hproj.symm, hboundary, hq, hfirst⟩

end TauCeti.Toric.Fan
