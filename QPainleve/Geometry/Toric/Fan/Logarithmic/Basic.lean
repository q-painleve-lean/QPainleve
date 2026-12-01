/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Logarithmic.Factorization
public import QPainleve.Geometry.Toric.Fan.InternalBlowup
public import QPainleve.Geometry.Toric.Fan.Subdivision

import Mathlib.Analysis.Complex.Polynomial.Basic
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.Geometry.Toric.BaseChange.Fan.Map
import QPainleve.Geometry.Toric.Fan.Boundary.SmoothPoint
import QPainleve.Geometry.Toric.Fan.StarSubdivision.Transport
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

/-!
# Toric factorization of logarithmic blowup towers

A specified logarithmic point blowup tower over a complete regular toric surface
is an ordered internal blowup tower over a subdivision. Its projection to the original
surface and its final boundary come from this toric model, and the original ordered
center schemes retain their maps to the base.

The factorization into corner and internal operations follows Lutz's appendix to
Hacking and Keating, [*Homological mirror symmetry for log Calabi–Yau surfaces*][HKL],
Definition 8.1 and Theorem 8.4.

[HKL]: https://arxiv.org/abs/2005.05010v3
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QPainleve QPainleve.BlowupTower TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} {S Y : Scheme} {n m : ℕ}

local notation "X[" Δ "]" => algebraicRealization Δ
local notation "s[" Δ "]" => algebraicRealizationStructureMap Δ
local notation "rankTwo(" b ")" => (Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2))
local notation "center[" Δ "," b "," ρ "," a "," h "]" =>
  comapEffectiveCartier (Iso.inv (Fan.boundarySubschemeComplexIso Δ h)) (Ray.internalCenter b ρ a)

private theorem exists_coordinates_of_orderedFactorization (b : Module.Basis (Fin 2) ℤ N)
    (hΨ : Ψ.IsRegular) (hc : Ψ.IsComplete)
    {X : Scheme} {D : X.IdealSheafData} {s : X ⟶ Spec (.of ℂ)}
    {T : BlowupTower X n Y} {P : Y.IdealSheafData} {c : Fin m → Over X}
    (h : IsLogarithmicBoundaryTower D s T P c)
    (F : IsLogarithmicBoundaryTower.OrderedFactorization D s T P c)
    (d : (Ψ.boundaryIdeal hc.nonempty_cones).subscheme ≅ F.boundary.subscheme)
    (hd : d.hom ≫ F.boundary.subschemeι ≫ F.tower.toBase ≫ s =
      (Ψ.boundaryIdeal hc.nonempty_cones).subschemeι ≫ s[Ψ]) :
    let := hc.nonempty_cones
    ∃ (ρ : Fin m → Ψ.Ray) (u : Fin m → ℂˣ),
      ∀ j, (center[Ψ,b,ρ j,u j,inferInstance]).val = (F.center j ≫ d.inv).ker := by
  let := hc.nonempty_cones
  let a (j : Fin m) := F.center j ≫ d.inv
  let e := Ψ.boundarySubschemeComplexIso hc.nonempty_cones
  have he : e.hom ≫ ((Ψ.boundaryIdeal hc.nonempty_cones).subschemeι ≫ s[Ψ]) =
      (Ψ.toricBoundaryIdeal ℂ hc.nonempty_cones).subschemeι ≫ Ψ.finiteFanSchemeToSpec ℂ := by
    rw [← Category.assoc, Ψ.boundarySubschemeComplexIso_hom_subschemeι,
      Category.assoc, Ψ.finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap]
  have H (j : Fin m) : ∃ (ρ : Ψ.Ray) (u : ℂˣ),
      (center[Ψ,b,ρ,u,inferInstance]).val = (a j).ker := by
    obtain ⟨hred, ⟨y⟩, hsingle⟩ := h.center_is_reduced_point j
    have := F.isClosedImmersion_center j
    have : IsClosedImmersion (a j) := inferInstanceAs (IsClosedImmersion (F.center j ≫ d.inv))
    have : Nonempty (c j).left := ⟨y⟩
    let p := a j y
    have hy : d.hom p = F.center j y := by
      have he := congrArg (fun f : (c j).left ⟶ F.boundary.subscheme ↦ f y)
        (by simp [a] : a j ≫ d.hom = F.center j)
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans he
    have hs : (((Ψ.boundaryIdeal hc.nonempty_cones).subschemeι ≫ s[Ψ]).stalkMap
        p).hom.FormallySmooth := by
      rw [← hd]
      exact (RingHom.FormallySmooth.respectsIso.stalkMap_comp_isOpenImmersion_iff _ _ _).mpr
        (hy.symm ▸ F.formallySmooth_stalkMap_center j y)
    have hrange : Set.range (a j) = {p} :=
      Set.range_eq_singleton fun x ↦ congrArg (a j) (hsingle.elim x y)
    have hp : IsClosed ({p} : Set _) := hrange ▸ (a j).isClosedEmbedding.isClosed_range
    obtain ⟨ρ, u, hu⟩ :=
      Ψ.exists_internalCenter_eq_ker_fromSpecResidueField_of_iso ℂ b hΨ hc e he p hp hs
    refine ⟨ρ, u, ?_⟩
    rw [comapEffectiveCartier_val, hu]
    rw [(a j).ker_eq_vanishingIdeal_support, Scheme.ker_fromSpecResidueField_eq_vanishingIdeal]
    apply congrArg vanishingIdeal
    apply SetLike.coe_injective
    rw [(a j).support_ker, hrange]
    rfl
  choose ρ u hu using H
  exact ⟨ρ, u, hu⟩

/-- A logarithmic point blowup tower over a complete regular toric surface factors as
the ordered internal blowups of a regular toric subdivision. The comparison is over the
specified projection and identifies the strict boundary. Each original center scheme
maps into the subdivided boundary with its binomial ideal and its original map to the
base. Repeated centers keep their indices and so retain the infinitely near blowups. -/
theorem exists_toric_internal_factorization (b : Module.Basis (Fin 2) ℤ N)
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) {T : BlowupTower X[Φ] n Y}
    {P : Y.IdealSheafData} {c : Fin m → Over X[Φ]}
    (h : IsLogarithmicBoundaryTower (Φ.boundaryIdeal hc.nonempty_cones) s[Φ] T P c) :
    ∃ (Ψ : Fan i) (_ : Ψ.IsRegular) (H : Ψ.IsSubdivision Φ),
      let := H.nonempty_cones_of_nonempty hc.nonempty_cones
      ∃ (ρ : Fin m → Ψ.Ray) (u : Fin m → ℂˣ),
        let A := Ψ.internalBlowupTower b ρ u
        ∃ (e : A.1 ≅ Y)
          (a : ∀ j, (c j).left ⟶ (Ψ.boundaryIdeal inferInstance).subscheme),
          e.hom ≫ T.toBase = A.2.toTower.toBase ≫ H.toFanHom.algebraicMap ∧
          P.comap e.hom = A.2.boundaryι.ker ∧
          (∀ j, IsClosedImmersion (a j)) ∧
          ∀ j, (a j).ker = (center[Ψ,b,ρ j,u j,inferInstance]).val ∧
            a j ≫ (Ψ.boundaryIdeal inferInstance).subschemeι ≫ H.toFanHom.algebraicMap =
              (c j).hom := by
  have : IsReduced (Φ.boundaryIdeal hc.nonempty_cones).subscheme := by
    rw [Φ.boundaryIdeal_def]
    infer_instance
  obtain ⟨F⟩ := h.nonempty_orderedFactorization
  let eΦ := Φ.finiteFanSchemeComplexIso
  have hs : eΦ.hom ≫ s[Φ] = Φ.finiteFanSchemeToSpec ℂ :=
    Φ.finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap
  have hD := congrArg Scheme.IdealSheafData.support
    (Φ.comap_boundaryIdeal_finiteFanSchemeComplexIso hc.nonempty_cones)
  obtain ⟨Ψ, hΨ, hc', H, t, ht, htD⟩ :=
    Φ.exists_toric_subdivision_of_nodal_boundary_tower_of_iso ℂ hΦ hc
      ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)) F.isNodal eΦ hs hD
  let eΨ := Ψ.finiteFanSchemeComplexIso
  let g := eΨ.symm ≪≫ t
  have hg : g.hom ≫ F.tower.toBase = H.toFanHom.algebraicMap := by
    simp only [g, Iso.trans_hom, Iso.symm_hom, Category.assoc, ht]
    rw [← Category.assoc eΨ.inv, H.toFanHom.finiteFanSchemeComplexIso_inv_comp_finiteFanSchemeHom]
    simp only [eΦ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hB : (((Φ.boundaryIdeal hc.nonempty_cones).comap F.tower.toBase).radical).comap g.hom =
      Ψ.boundaryIdeal hc'.nonempty_cones := by
    rw [Iso.trans_hom, Iso.symm_hom, comap_comp, htD,
      ← Ψ.comap_boundaryIdeal_finiteFanSchemeComplexIso hc'.nonempty_cones, ← comap_comp]
    simp only [eΨ, Iso.inv_hom_id, comap_id]
  let := hc'.nonempty_cones
  let B := Ψ.boundaryIdeal hc'.nonempty_cones
  have hB' : F.boundary.comap g.hom = B := F.boundary_eq ▸ hB
  let fD := subschemeMap B F.boundary g.hom (le_map_iff_comap_le.mpr hB'.le)
  have hd : fD ≫ F.boundary.subschemeι = B.subschemeι ≫ g.hom :=
    subschemeMap_subschemeι _ _ _ _
  have hpb := isPullback_of_isClosedImmersion B.subschemeι F.boundary.subschemeι
    fD g.hom hd.symm (by simpa only [ker_subschemeι] using hB')
  have := hpb.isIso_snd_of_isIso
  let d := asIso fD
  have hdBase : d.hom ≫ F.boundary.subschemeι ≫ F.tower.toBase =
      B.subschemeι ≫ H.toFanHom.algebraicMap := by
    have hd' : d.hom ≫ F.boundary.subschemeι = B.subschemeι ≫ g.hom := hd
    rw [← Category.assoc, hd', Category.assoc, hg]
  let a (j : Fin m) := F.center j ≫ d.inv
  have ha (j : Fin m) : IsClosedImmersion (a j) := by
    have := F.isClosedImmersion_center j
    exact inferInstanceAs (IsClosedImmersion (F.center j ≫ d.inv))
  obtain ⟨ρ, u, hu⟩ := exists_coordinates_of_orderedFactorization b hΨ hc' h F d (by
    rw [reassoc_of% hdBase, FanHom.algebraicMap_comp_algebraicRealizationStructureMap])
  let Matches (L : Σ W, WithBoundary B.subschemeι m W) :=
    ∃ f : L.1 ≅ F.internalTower.1, IsLift g L.2.toTower F.internalTower.2.toTower f ∧
      L.2.boundaryι ≫ f.hom = d.hom ≫ F.internalTower.2.boundaryι
  have hlift : Matches (Ψ.internalBlowupTower b ρ u) := by
    rw [Ψ.internalBlowupTower_eq_alongBoundary]
    exact exists_isLift_alongBoundary g d hd.symm _ _ (by
      intro j
      rw [hu, ← Scheme.Hom.comap_ker_comp_of_isClosedImmersion (a j) d.hom]
      simp [a])
  obtain ⟨f, hf, hbound⟩ := hlift
  refine ⟨Ψ, hΨ, H, ρ, u, f ≪≫ F.iso, a, ?_, ?_, ha, fun j ↦ ⟨(hu j).symm, ?_⟩⟩
  · simp only [Iso.trans_hom, Category.assoc, F.iso_hom_toBase,
      ← Category.assoc f.hom, hf.hom_toBase, Category.assoc, hg]
  · rw [Iso.trans_hom, comap_comp, F.comap_boundary_iso_hom,
      ← Scheme.Hom.comap_ker_comp_of_isClosedImmersion
        (Ψ.internalBlowupTower b ρ u).2.boundaryι f.hom,
      hbound, Scheme.Hom.ker_comp_of_isIso]
  · rw [← hdBase]
    simpa only [a, Category.assoc, Iso.inv_hom_id_assoc] using F.center_toBase j

/-- A specified logarithmic point blowup tower over a complete regular toric surface
factors as a native toric subdivision followed by ordered internal binomial blowups.
The projection and the final boundary agree as schemes, and each binomial center has the
same morphism to the original surface as its labeled residue scheme. The construction
allows repeated centers and uses the given lattice basis for the binomial coordinates. -/
theorem exists_toric_internal_factorization_with_binomial_centers
    (b : Module.Basis (Fin 2) ℤ N) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    {T : BlowupTower X[Φ] n Y}
    {P : Y.IdealSheafData} {c : Fin m → Over X[Φ]}
    (hT : IsLogarithmicBoundaryTower (Φ.boundaryIdeal hc.nonempty_cones) s[Φ] T P c) :
    ∃ (Ψ : Fan i) (_ : Ψ.IsRegular) (u : Ψ.IsSubdivision Φ)
      (ρ : Fin m → Ψ.Ray) (z : Fin m → ℂˣ),
      let : Nonempty Ψ.cones := u.nonempty_cones_of_nonempty hc.nonempty_cones
      let A := Ψ.internalBlowupTower b ρ z
      ∃ e : A.1 ≅ Y, e.hom ≫ T.toBase = A.2.toTower.toBase ≫ u.toFanHom.algebraicMap ∧
        P.comap e.hom = A.2.boundaryι.ker ∧
        ∀ j, ∃ a : Spec (.of ℂ) ≅ (c j).left,
          (ρ j).binomialCenterOnBoundary rankTwo(b) (b.detDualEquiv_self _)
              ((ρ j).surjective_detCharacter b) (z j) ≫
              (Ψ.boundarySubschemeComplexIso inferInstance).hom ≫
                (Ψ.boundaryIdeal inferInstance).subschemeι ≫ u.toFanHom.algebraicMap =
            a.hom ≫ (c j).hom := by
  obtain ⟨Ψ, hΨ, u, ρ, z, e, a, he, hP, ha, hcenter⟩ :=
    Φ.exists_toric_internal_factorization b hΦ hc hT
  let : Nonempty Ψ.cones := u.nonempty_cones_of_nonempty hc.nonempty_cones
  refine ⟨Ψ, hΨ, u, ρ, z, e, he, hP, fun j ↦ ?_⟩
  let p₀ : Spec (.of ℂ) ⟶ (Ψ.toricBoundaryIdeal ℂ inferInstance).subscheme :=
    (ρ j).binomialCenterOnBoundary rankTwo(b) (b.detDualEquiv_self _)
      ((ρ j).surjective_detCharacter b) (z j)
  let p := p₀ ≫ (Ψ.boundarySubschemeComplexIso inferInstance).hom
  have : IsClosedImmersion (a j) := ha j
  let : IsClosedImmersion p₀ := (ρ j).isClosedImmersion_binomialCenterOnBoundary
    rankTwo(b) (b.detDualEquiv_self _) ((ρ j).surjective_detCharacter b) (z j)
  have : IsClosedImmersion p := inferInstanceAs
    (IsClosedImmersion (p₀ ≫ (Ψ.boundarySubschemeComplexIso inferInstance).hom))
  have hk : (a j).ker = p.ker := by
    rw [(hcenter j).1, comapEffectiveCartier_val, ← map_hom_eq_comap_inv,
      Ray.internalCenter_val, map_ker]
  have := IsClosedImmersion.isIso_lift (a j) p hk
  let d := asIso (IsClosedImmersion.lift (a j) p hk.le)
  have hd : d.hom ≫ a j = p := IsClosedImmersion.lift_fac _ _ _
  refine ⟨d, ?_⟩
  change p ≫ _ ≫ _ = _
  rw [← hd, Category.assoc, (hcenter j).2]

end TauCeti.Toric.Fan
