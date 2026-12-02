/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Mutation.Tower
public import QPainleve.AlgebraicGeometry.RationalMap.Composition.Basic

import QPainleve.AlgebraicGeometry.Modules.Differentials.PoleIdeal

/-!
# Pole ideals on isomorphic resolutions of toric mutations

A regular projection on a specified resolving surface can be presented by a
closed point tower on an isomorphic surface. The two regular projections of a
toric elementary transformation then have the same pole factorizations on the
specified surface.
-/

public section

open AlgebraicGeometry CategoryTheory Module PointedCone
open QPainleve QPainleve.BlowupTower TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

variable (K : Type) [Field K] [PerfectField K]

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} (b : Basis (Fin 2) ℤ N) (ρ : Φ.Ray)
  (hOpp : hull ℝ {i (-ρ.primitiveGenerator)} ∈ Φ.cones) (c : Kˣ)

local notation "S" => Spec (CommRingCat.of K)
local notation "X[" Δ "]" => Fan.finiteFanScheme K Δ
local notation "s[" Δ "]" => (X[Δ] ↘ S)
local notation "hv" => Ray.primitiveGenerator_ne_zero ρ
local notation "hp" => Ray.hull_primitiveGenerator_mem ρ
local notation "Ψ" => Φ.mutationFan b hv hp hOpp
local notation "B[" Δ "," h "]" => Fan.toricBoundaryIdeal K Δ (IsComplete.nonempty_cones h)
local notation "rankTwo" => Eq.trans (finrank_eq_card_basis b) (Fintype.card_fin 2)

variable {Y W : Scheme} {n : ℕ} {T : BlowupTower (Φ.finiteFanScheme K) n W}

/-- The pole factorization criterion for a resolved mutation, transported to an
isomorphic resolving surface. The regular mutated projection respects the
structure map determined by the original projection. -/
theorem Ray.mutation_resolution_poleIdeal_iff_of_iso (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (hT : IsClosedPointTower X[Φ] T) (e : Y ≅ W) [Y.Over S]
    (he : e.hom ≫ T.toBase ≫ s[Φ] = Y ↘ S)
    (r : W ⟶ X[Ψ]) (D : Y.IdealSheafData) :
    letI : Nonempty Φ.cones := hc.nonempty_cones
    letI : SmoothOfRelativeDimension 2 s[Φ] :=
      (Φ.finiteFanScheme_over K).symm ▸
        (rankTwo ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec K hΦ)
    letI : IsIntegral W := hT.isIntegral s[Φ]
    letI : IsModification T.toBase := hT.isModification_of_smoothOfRelativeDimension_two s[Φ]
    T.toBase.toRationalMap.comp (Φ.mutationPartialMap K b (c : K) hv hp hOpp).toRationalMap =
      r.toRationalMap →
    let hdimY : SmoothOfRelativeDimension 2 (Y ↘ S) :=
      haveI := (smoothOfRelativeDimension_isStableUnderBaseChange 2).respectsIso
      he ▸ (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 2)
        e.hom (T.toBase ≫ s[Φ])).mpr (hT.smoothOfRelativeDimension s[Φ])
    letI : Smooth (Y ↘ S) := hdimY.smooth
    letI : (e.hom ≫ T.toBase).IsOver S := ⟨(Category.assoc _ _ _).trans he⟩
    ∃ hover : (e.hom ≫ r).IsOver S, letI := hover
      B[Φ,hc].comap (e.hom ≫ T.toBase) = D * ramificationIdealSheaf K (e.hom ≫ T.toBase) ↔
      B[Ψ, (Φ.isComplete_mutationFan_iff b hv hp hOpp).mpr hc].comap (e.hom ≫ r) =
        D * ramificationIdealSheaf K (e.hom ≫ r) := by
  intro hr hdimY
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : SmoothOfRelativeDimension 2 s[Φ] :=
    (Φ.finiteFanScheme_over K).symm ▸
        (rankTwo ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec K hΦ)
  let : IsIntegral W := hT.isIntegral s[Φ]
  let : IsModification T.toBase := hT.isModification_of_smoothOfRelativeDimension_two s[Φ]
  let : W.Over S := ⟨T.toBase ≫ s[Φ]⟩
  let : e.hom.IsOver S := ⟨he⟩
  let : T.toBase.IsOver S := ⟨rfl⟩
  let : SmoothOfRelativeDimension 2 (W ↘ S) := hT.smoothOfRelativeDimension s[Φ]
  let : Smooth (W ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  let := hdimY
  let : Smooth (Y ↘ S) := hdimY.smooth
  let : (e.hom ≫ T.toBase).IsOver S := ⟨(Category.assoc _ _ _).trans he⟩
  let hΨ := (Φ.isRegular_mutationFan_iff b hv hp hOpp).mpr hΦ
  let : Nonempty (Ψ).cones := ((Φ.isComplete_mutationFan_iff b hv hp hOpp).mpr hc).nonempty_cones
  let : SmoothOfRelativeDimension 2 (X[Ψ] ↘ S) :=
    ((Ψ).finiteFanScheme_over K).symm ▸
      (rankTwo ▸ (Ψ).smoothOfRelativeDimension_finiteFanSchemeToSpec K hΨ)
  obtain ⟨hover, hpole⟩ := ρ.mutation_resolution_poleIdeal_iff K b hOpp c hT hΦ r
    (D.comap e.inv) hr
  let : r.IsOver S := hover
  let : (e.hom ≫ r).IsOver S := inferInstance
  refine ⟨‹_›, ?_⟩
  have hsource := comap_eq_mul_ramificationIdealSheaf_comp_iff_of_isIso K e.hom T.toBase 2
    (D := B[Φ,hc]) (Q := D)
  have htarget := comap_eq_mul_ramificationIdealSheaf_comp_iff_of_isIso K e.hom r 2
    (D := B[Ψ,(Φ.isComplete_mutationFan_iff b hv hp hOpp).mpr hc]) (Q := D)
  rw [IsIso.inv_eq_of_hom_inv_id e.hom_inv_id] at hsource htarget
  rw [hT.ramificationIdealSheafToBase_def K] at hpole
  exact hsource.trans (hpole.trans htarget.symm)

/-- The pole criterion is invariant under isomorphisms identifying the source and
target bases with the toric mutation models and carrying their boundary ideals. -/
theorem Ray.mutation_resolution_poleIdeal_iff_of_baseIso
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) {X Y W : Scheme}
    [X.Over S] [Y.Over S] [SmoothOfRelativeDimension 2 (X ↘ S)]
    [SmoothOfRelativeDimension 2 (Y ↘ S)] (a : X[Φ] ≅ X) (d : X[Ψ] ≅ Y)
    [a.hom.IsOver S] [d.hom.IsOver S] [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (I : X.IdealSheafData) (J : Y.IdealSheafData)
    (hI : (B[Φ,hc]).comap a.inv = I)
    (hJ : (B[Ψ,(Φ.isComplete_mutationFan_iff b hv hp hOpp).mpr hc]).comap d.inv = J)
    {n : ℕ} {T : BlowupTower X n W} (hT : IsClosedPointTower X T)
    (r : W ⟶ Y) (D : W.IdealSheafData) :
    letI : Nonempty Φ.cones := hc.nonempty_cones
    letI : IsIntegral W := hT.isIntegral (X ↘ S)
    letI : IsModification T.toBase :=
      hT.isModification_of_smoothOfRelativeDimension_two (X ↘ S)
    T.toBase.toRationalMap.comp
      ((Φ.mutationPartialMap K b (c : K) hv hp hOpp).toRationalMap.isoCongr a d) =
        r.toRationalMap →
    letI : W.Over S := ⟨T.toBase ≫ (X ↘ S)⟩
    letI : Smooth (W ↘ S) := (hT.smoothOfRelativeDimension (X ↘ S)).smooth
    ∃ hover : r.IsOver S, letI := hover
      I.comap T.toBase = D * hT.ramificationIdealSheafToBase K ↔
        J.comap r = D * ramificationIdealSheaf K r := by
  intro hr
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : Nonempty (Ψ).cones := ((Φ.isComplete_mutationFan_iff b hv hp hOpp).mpr hc).nonempty_cones
  let : SmoothOfRelativeDimension 2 s[Φ] := by
    rw [Φ.finiteFanScheme_over K]
    exact rankTwo ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec K hΦ
  let : SmoothOfRelativeDimension 2 s[Ψ] := by
    rw [(Ψ).finiteFanScheme_over K]
    exact rankTwo ▸ (Ψ).smoothOfRelativeDimension_finiteFanSchemeToSpec K
      ((Φ.isRegular_mutationFan_iff b hv hp hOpp).mpr hΦ)
  let : IsIntegral W := hT.isIntegral (X ↘ S)
  let : IsModification T.toBase := hT.isModification_of_smoothOfRelativeDimension_two (X ↘ S)
  let : W.Over S := ⟨T.toBase ≫ (X ↘ S)⟩
  let : T.toBase.IsOver S := ⟨rfl⟩
  let : SmoothOfRelativeDimension 2 (W ↘ S) := hT.smoothOfRelativeDimension (X ↘ S)
  let : Smooth (W ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  let : a.inv.IsOver S := ⟨by rw [← comp_over a.hom S, Iso.inv_hom_id_assoc]⟩
  let : d.inv.IsOver S := ⟨by rw [← comp_over d.hom S, Iso.inv_hom_id_assoc]⟩
  let U := T.transport a.symm
  have hU := U.isLift.isClosedPointTower hT
  let : IsIntegral U.top := hU.isIntegral s[Φ]
  let : IsModification U.tower.toBase := hU.isModification_of_smoothOfRelativeDimension_two s[Φ]
  let q := U.iso.inv ≫ r ≫ d.inv
  let μ := (Φ.mutationPartialMap K b (c : K) hv hp hOpp).toRationalMap
  have h₀ : U.iso.hom ≫ U.tower.toBase = T.toBase ≫ a.inv := U.isLift.hom_toBase
  have h₁ : U.iso.hom ≫ q = r ≫ d.inv := by
    simp only [q, Iso.hom_inv_id_assoc]
  have hq : U.tower.toBase.toRationalMap.comp μ = q.toRationalMap := by
    have h := (Scheme.RationalMap.comp_isoCongr_eq_toRationalMap_iff μ a d
      T.toBase r).mp hr
    have hbase := congrArg (U.iso.inv ≫ ·) h₀
    simp only [Iso.inv_hom_id_assoc] at hbase
    simpa only [q, ← Scheme.RationalMap.comp_assoc,
      Scheme.RationalMap.comp_toRationalMap, Scheme.Hom.toRationalMap_compHom,
      Category.assoc, ← hbase] using congrArg (U.iso.inv.toRationalMap.comp ·) h
  have he : U.iso.hom ≫ U.tower.toBase ≫ s[Φ] = W ↘ S :=
    ((reassoc_of% h₀) _).trans (comp_over (T.toBase ≫ a.inv) S)
  obtain ⟨hover, hPole⟩ := ρ.mutation_resolution_poleIdeal_iff_of_iso
    K b hOpp c hΦ hc hU U.iso he q D hq
  let : (U.iso.hom ≫ q).IsOver S := hover
  have hrOver : r.IsOver S := ⟨by
    have h := comp_over (U.iso.hom ≫ q) S
    rw [h₁, Category.assoc, comp_over d.inv S] at h
    exact h⟩
  let := hrOver
  let : Smooth (X ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  let : Smooth (Y ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  let : Smooth s[Φ] := SmoothOfRelativeDimension.smooth 2 _
  let : Smooth s[Ψ] := SmoothOfRelativeDimension.smooth 2 _
  have hram₀ : ramificationIdealSheaf K (T.toBase ≫ a.inv) =
      hT.ramificationIdealSheafToBase K := by
    rw [ramificationIdealSheaf_comp K T.toBase a.inv 2,
      ramificationIdealSheaf_eq_top_of_isOpenImmersion K a.inv, comap_top, mul_top,
      hT.ramificationIdealSheafToBase_def K]
  have hram₁ : ramificationIdealSheaf K (r ≫ d.inv) = ramificationIdealSheaf K r := by
    rw [ramificationIdealSheaf_comp K r d.inv 2,
      ramificationIdealSheaf_eq_top_of_isOpenImmersion K d.inv, comap_top, mul_top]
  refine ⟨hrOver, ?_⟩
  simpa only [hram₀, hram₁, h₀, h₁, comap_comp, hI, hJ] using hPole

end TauCeti.Toric.Fan
