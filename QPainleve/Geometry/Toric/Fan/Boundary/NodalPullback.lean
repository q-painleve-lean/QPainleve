/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Nodal.AlongBoundary
public import QPainleve.Geometry.Toric.Fan.InternalBlowup

import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Pullback
import QPainleve.Geometry.Toric.Fan.FunctionField
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Nodal projections of toric internal models

The binomial centers lie on the smooth open orbit charts of the reduced toric boundary.
Consequently a nodal blowup tower of the fan surface pulls back to a nodal blowup tower
on each ordered internal model. This gives a nodal projection when comparing internal
models built over a toric subdivision.
-/

public section

open AlgebraicGeometry CategoryTheory Limits QPainleve QPainleve.BlowupTower
open TauCeti.AlgebraicGeometry

open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [hΦ : Nonempty Φ.cones]

local notation "D₀" => Φ.boundaryIdeal hΦ
local notation "base" => Φ.algebraicRealizationStructureMap

private theorem not_isNodeAt_mem_support_internalCenter (b : Module.Basis (Fin 2) ℤ N)
    (ρ : Φ.Ray) (c : ℂˣ) {x : (D₀).subscheme}
    (hx : x ∈ (comapEffectiveCartier (Φ.boundarySubschemeComplexIso hΦ).inv
      (ρ.internalCenter b c)).val.support) :
    ¬ ((D₀).subschemeι ≫ base).IsNodeAt x := by
  let e := Φ.boundarySubschemeComplexIso hΦ
  let E := Φ.toricBoundaryIdeal ℂ hΦ
  let g := E.subschemeι ≫ Φ.finiteFanSchemeToSpec ℂ
  let f := (D₀).subschemeι ≫ base
  have he : e.hom ≫ f = g := by
    rw [← Category.assoc, Φ.boundarySubschemeComplexIso_hom_subschemeι,
      Category.assoc, Φ.finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap]
  have hdim := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)
  let χ := (b.detDualEquiv ρ.primitiveGenerator).toAddMonoidHom
  have hχ : χ ρ.primitiveGenerator = 0 := b.detDualEquiv_self _
  let hprim := ρ.surjective_detCharacter b
  let a : Spec (.of ℂ) ⟶ E.subscheme := ρ.binomialCenterOnBoundary hdim hχ hprim c
  let j := ρ.orbitToBoundary (k := ℂ) hdim hχ hprim
  let : IsClosedImmersion a := ρ.isClosedImmersion_binomialCenterOnBoundary hdim hχ hprim c
  have hx' : e.inv x ∈ Set.range a := by
    rw [comapEffectiveCartier_val, Scheme.IdealSheafData.support_comap] at hx
    change e.inv x ∈ ((ρ.internalCenter b c).val.support : Set E.subscheme) at hx
    rw [Ray.internalCenter_val, Scheme.Hom.support_ker,
      a.isClosedEmbedding.isClosed_range.closure_eq] at hx
    exact hx
  obtain ⟨p, hp⟩ :=
    ρ.range_binomialCenterOnBoundary_subset_range_orbitToBoundary hdim hχ hprim c hx'
  intro hn
  have hnode : g.IsNodeAt (j p) := by
    have hxp : e.hom (j p) = x := hp ▸ (Scheme.homeoOfIso e).apply_symm_apply x
    rw [← he]
    exact (f.isNodeAt_comp_iff_of_isOpenImmersion e.hom (j p)).mpr (hxp.symm ▸ hn)
  have hsm : SmoothOfRelativeDimension 1 (j ≫ g) :=
    ρ.smoothOfRelativeDimension_orbitToBoundary ℂ hdim hχ hprim
  have hn' := (g.isNodeAt_comp_iff_of_isOpenImmersion j p).mpr hnode
  let : Smooth (j ≫ g) := hsm.smooth
  apply (j ≫ g).not_isNodeAt_of_mem_smoothLocus _ hn'
  rw [(j ≫ g).smoothLocus_eq_top]
  trivial

/-- The ordered internal blowup projection is an isomorphism over every node of
the toric boundary. -/
theorem mem_isoLocus_internalBlowupTower_toBase_of_isNodeAt
    {m : ℕ} (b : Module.Basis (Fin 2) ℤ N) (ρ : Fin m → Φ.Ray) (c : Fin m → ℂˣ)
    {p : (D₀).subscheme} (hp : ((D₀).subschemeι ≫ base).IsNodeAt p) :
    (D₀).subschemeι p ∈ (internalBlowupTower b ρ c).2.toTower.toBase.isoLocus := by
  rw [internalBlowupTower_eq_alongBoundary]
  apply mem_isoLocus_toBase_alongBoundary
  intro j h
  obtain ⟨q, hq, he⟩ := h
  obtain rfl := (D₀).subschemeι.injective he
  exact not_isNodeAt_mem_support_internalCenter b (ρ j) (c j) hq hp

/-- A nodal blowup tower of the toric boundary pulls back to a nodal tower of the
strict boundary of the ordered internal model, with the same number of nodal blowups.
The comparison allows repeated binomial centers, and gives a cartesian square over
the original fan scheme. -/
theorem exists_isPullback_nodalBoundaryTower_internalBlowupTower
    {n m : ℕ} {Y : Scheme} {T : BlowupTower Φ.algebraicRealization n Y}
    (hT : IsNodalBoundaryTower (D₀) base (𝟙 _) T)
    (b : Module.Basis (Fin 2) ℤ N) (ρ : Fin m → Φ.Ray) (c : Fin m → ℂˣ) :
    let U := internalBlowupTower b ρ c
    ∃ (Z : Scheme) (R : BlowupTower U.1 n Z) (g : Z ⟶ Y),
      IsNodalBoundaryTower U.2.boundaryι.ker (U.2.toTower.toBase ≫ base) (𝟙 U.1) R ∧
      IsPullback g R.toBase T.toBase U.2.toTower.toBase := by
  have hD : IsReduced (D₀).subscheme := by
    rw [Fan.boundaryIdeal_def]
    infer_instance
  have hb : IsNodalBoundaryTower (D₀).subschemeι.ker base (𝟙 _) T := by
    simpa only [Scheme.IdealSheafData.ker_subschemeι] using hT
  dsimp only
  rw [internalBlowupTower_eq_alongBoundary]
  exact IsNodalBoundaryTower.exists_isPullback_alongBoundary_of_avoids_nodes
    (D₀).subschemeι hb _ (fun j _ hp ↦ not_isNodeAt_mem_support_internalCenter b (ρ j) (c j) hp)

end TauCeti.Toric.Fan
