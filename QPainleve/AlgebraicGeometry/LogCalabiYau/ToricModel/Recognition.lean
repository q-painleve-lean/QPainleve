/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import QPainleve.AlgebraicGeometry.Curves.Node.NumberedPrime
public import QPainleve.AlgebraicGeometry.IdealSheaf.Boundary.Complexity
public import QPainleve.AlgebraicGeometry.LogCalabiYau.CyclePair
public import QPainleve.AlgebraicGeometry.Modules.Differentials.Canonical
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Boundary.StrictTransform
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.LogCalabiYau
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Minimal.Model
import QPainleve.AlgebraicGeometry.Modules.Differentials.Restriction
import QPainleve.Geometry.Toric.Algebraic.Surface.Hirzebruch.BoundarySplit
import QPainleve.Geometry.Toric.Algebraic.Surface.Hirzebruch.Classification
import QPainleve.Geometry.Toric.Algebraic.Surface.ProjectivePlane.ZeroComplexityTower
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Toric recognition at boundary complexity zero

A complexity-zero anticanonical cycle on a smooth projective rational surface
descends to a complexity-zero cycle on its minimal model. Recognition on the
projective plane and Hirzebruch surfaces and toric realization of the intervening
nodal tower identify the original pair with a complete regular toric pair.

This supplies the toric recognition of the contracted model in the proof of
[Gross, Hacking and Keel, Theorem 1.8][GHK] and Layer 6 (§6.5) of Tau Ceti's
`LogCalabiYauPairs` roadmap.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.exists_toric_iso_of_hasBoundaryComplexity_zero`:
  toric recognition of complexity-zero anticanonical cycles.
* `QPainleve.CyclePair.exists_toric_pairIso_of_hasBoundaryComplexity_zero`: surface-pair
  toric recognition at boundary complexity zero.
* `QPainleve.CyclePair.exists_toric_pairIso_iff_hasBoundaryComplexity_zero` and
  `QPainleve.CyclePair.exists_toric_pairIso_iff_boundary_self_add`: bidirectional toric
  characterizations `toric ↔ HasBoundaryComplexity 0 ↔ D² + n = 12`.

[GHK]: https://arxiv.org/html/1211.6367v5#S2
-/

public section

open AlgebraicGeometry CategoryTheory QPainleve TauCeti.AlgebraicGeometry TauCeti.Toric
open TauCeti.AlgebraicGeometry.BlowupTower LineBundleClass

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable (K : Type) [Field K] [IsAlgClosed K]

local notation "S" => Spec (CommRingCat.of K)
local notation "g(" X ")" => (X ↘ S)
local notation "canonicalClass(" X ")" => LineBundleClass.mk (Scheme.canonicalBundle K X 2)

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (b : Module.Basis (Fin 2) ℤ N)

private theorem exists_toric_iso_of_hirzebruch_model
    {Φ : Fan i} (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (k : ℕ) (r : Fin 4 ≃ Φ.Ray)
    (hr : (fun j ↦ (r j).primitiveGenerator) =
      ![b 0, b 1, -b 0, (k : ℤ) • b 0 - b 1])
    {Y : Scheme} [Y.Over S] [SmoothOfRelativeDimension 2 g(Y)]
    (e : (Φ.finiteFanScheme K) ≅ Y) (he : e.hom ≫ g(Y) = (Φ.finiteFanSchemeToSpec K))
    {D : Y.IdealSheafData} [PrestableFamily g(D.subscheme)] (hD : D.IsEffectiveCartier)
    (hcan : LineBundleClass.mk hD.toInvertibleSheaf = canonicalClass(Y))
    (hzero : D.HasBoundaryComplexity 0) :
    ∃ (Ψ : Fan i) (_ : Ψ.IsRegular) (_ : Ψ.IsComplete) (a : (Ψ.finiteFanScheme K) ≅ Y),
      a.hom ≫ g(Y) = (Ψ.finiteFanSchemeToSpec K) ∧
        D.comap a.hom = Ψ.boundaryIdealSheaf K := by
  let : e.hom.IsOver S := ⟨he.trans (Φ.finiteFanScheme_over K).symm⟩
  let : SmoothOfRelativeDimension 2 g((Φ.finiteFanScheme K)) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme K b
  let E := D.comap e.hom
  let hE : E.IsEffectiveCartier := hD.comap e.hom
  have hcanE : LineBundleClass.mk hE.toInvertibleSheaf = canonicalClass((Φ.finiteFanScheme K)) := by
    rw [← hD.pullback_mk_toInvertibleSheaf hE, hcan, pullback_mk, mk_pullback_canonicalBundle]
  have hzeroE : E.HasBoundaryComplexity 0 := (hasBoundaryComplexity_comap_iso e D).symm ▸ hzero
  let : IsReduced D.subscheme :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := g(D.subscheme))).isReduced
  let : IsReduced E.subscheme := (isReduced_subscheme_iff_radical_eq _).mpr (by
    simp only [E, radical_comap_of_isOpenImmersion,
      (isReduced_subscheme_iff_radical_eq D).mp inferInstance])
  obtain ⟨Ψ, hΨ, hcΨ, a, ha, hBa⟩ := Fan.exists_toric_of_hirzebruch_hasBoundaryComplexity_zero
    K b k hΦ hc r hr (Int.natCast_nonneg k) hE hzeroE hcanE
  refine ⟨Ψ, hΨ, hcΨ, a ≪≫ e, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, he, ← Fan.finiteFanScheme_over K, ha,
      Fan.finiteFanScheme_over K]
  · simpa only [Iso.trans_hom, comap_comp, E] using hBa

variable {b}

/-- A numbered anticanonical cycle of complexity zero on a smooth projective rational
surface is a toric pair. The isomorphism identifies the boundary ideal itself. -/
theorem exists_toric_iso_of_hasBoundaryComplexity_zero [NeZero (2 : K)]
    {X : Scheme} [X.Over S] [X.IsProjectiveOver K] [SmoothOfRelativeDimension 2 g(X)]
    [Scheme.IsRationalOver g(X)] (D : X.IdealSheafData)
    [PrestableFamily g(D.subscheme)] {n : ℕ} [NeZero n] {ι : Type*}
    {p : ι → g(D.subscheme).smoothLocus} (A : Scheme.NodalCycleNumbering p n)
    (b : Module.Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (hD : D.IsEffectiveCartier)
    (hcan : LineBundleClass.mk hD.toInvertibleSheaf =
      LineBundleClass.mk (Scheme.canonicalBundle K X 2))
    (hzero : D.HasBoundaryComplexity 0) :
    ∃ (Φ : Fan i) (_ : Φ.IsRegular) (_ : Φ.IsComplete) (e : (Φ.finiteFanScheme K) ≅ X),
      e.hom ≫ X ↘ S = (Φ.finiteFanSchemeToSpec K) ∧
        D.comap e.hom = Φ.boundaryIdealSheaf K := by
  obtain ⟨Y, s, _, W, T, e, hProj, hSmooth, hRat, hmin, hT, he, -⟩ :=
    X.exists_isClosedPointTower_of_minimal_model K
  let : Y.Over S := ⟨s⟩
  let : Y.IsProjectiveOver K := hProj
  let : SmoothOfRelativeDimension 2 g(Y) := hSmooth
  let : Scheme.IsRationalOver g(Y) := hRat
  let f := e.hom ≫ T.toBase
  let : f.IsOver S := ⟨he⟩
  rcases Y.exists_iso_projectivePlane_or_hirzebruch K b hi hmin with
    ⟨a, ha⟩ | ⟨Φ, hΦ, hc, k, r, a, -, hr, ha⟩
  · obtain ⟨Ψ, hΨ, hcΨ, -, -, u, -, -, -, hu, hU⟩ :=
      Fan.exists_toric_of_projectivePlane_tower_hasBoundaryComplexity_zero
        K b hi a ha hT e (f := f) rfl hD A hcan hzero
    exact ⟨Ψ, hΨ, hcΨ, u, hu, hU⟩
  let : Smooth s := hSmooth.smooth 2 s
  let : IsIntegral Y := hRat.isIntegral_of_smooth
  obtain ⟨hU, htotal, hzeroF, hF, hpre, hcanF, -⟩ :=
    hT.exists_numbering_of_hasBoundaryComplexity_zero_of_iso e (f := f) rfl hD A hcan hzero
  let : PrestableFamily g((D.map f).subscheme) := hpre
  obtain ⟨Ω, hΩ, hcΩ, w, hw, hBw⟩ :=
    exists_toric_iso_of_hirzebruch_model K b hΦ hc k r hr a ha hF hcanF hzeroF
  obtain ⟨Ψ, hΨ, hcΨ, H, v, hv, hV⟩ :=
    Fan.exists_toric_subdivision_of_nodal_boundary_tower_of_iso K hΩ hcΩ
      ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)) hU w hw (congrArg support hBw)
  let u := v ≪≫ e.symm
  have hu : u.hom ≫ f = v.hom ≫ T.toBase := by
    simp only [u, Iso.trans_hom, Iso.symm_hom, f, Category.assoc, Iso.inv_hom_id_assoc]
  refine ⟨Ψ, hΨ, hcΨ, u, ?_, ?_⟩
  · rw [← comp_over f S, ← Category.assoc, hu, hv, Category.assoc, hw,
      FanHom.schemeMap_comp_finiteFanSchemeToSpec (R := K)]
  · rw [← htotal, ← radical_comap_of_isOpenImmersion, ← comap_comp, hu, comap_comp,
      radical_comap_of_isOpenImmersion]
    exact hV

end AlgebraicGeometry.Scheme.IdealSheafData

namespace QPainleve.CyclePair

variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
  {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Every log Calabi–Yau cycle pair of boundary complexity zero is isomorphic as a surface pair
to a complete regular toric surface with its toric boundary. -/
theorem exists_toric_pairIso_of_hasBoundaryComplexity_zero
    {n : ℕ} [NeZero n] (P : CyclePair K n)
    (b : Module.Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (hzero : P.boundaryIdeal.HasBoundaryComplexity 0) :
    ∃ (Φ : Fan i) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete),
      Nonempty ((SurfacePair.ofToricFan K hΦ hc b).pair ≅ P.pair) := by
  obtain ⟨Φ, hΦ, hc, e, he, hB⟩ :=
    P.boundaryIdeal.exists_toric_iso_of_hasBoundaryComplexity_zero K P.cycle b hi
      P.isEffectiveCartier_boundaryIdeal P.anticanonical hzero
  obtain ⟨f, -, -⟩ := SurfacePair.existsUnique_pairIso_of_boundaryIdeal
    (SurfacePair.ofToricFan K hΦ hc b) P.toSurfacePair e
    (he.trans (Φ.finiteFanScheme_over K).symm) hB
  exact ⟨Φ, hΦ, hc, ⟨f⟩⟩

/-- **Toric recognition criterion (complexity form, Roadmap §6.5).** A log Calabi–Yau cycle pair
over an algebraically closed field of characteristic `≠ 2` is isomorphic as a surface pair to a
complete regular toric surface if and only if its boundary complexity is `0`. -/
theorem exists_toric_pairIso_iff_hasBoundaryComplexity_zero
    {n : ℕ} [NeZero n] (P : CyclePair K n)
    (b : Module.Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    (∃ (Φ : Fan i) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete),
      Nonempty ((SurfacePair.ofToricFan K hΦ hc b).pair ≅ P.pair)) ↔
      P.boundaryIdeal.HasBoundaryComplexity 0 := by
  refine ⟨?_, P.exists_toric_pairIso_of_hasBoundaryComplexity_zero b hi⟩
  rintro ⟨Φ, hΦ, hc, ⟨f⟩⟩
  have htoric := SurfacePair.hasBoundaryComplexity_ofToricFan K hΦ hc b
  rw [← SurfacePair.comap_boundaryIdeal_surfaceIso f,
    P.boundaryIdeal.hasBoundaryComplexity_comap_iso (SurfacePair.surfaceIso f)] at htoric
  exact htoric

/-- **Toric recognition criterion (Noether / `D² + n = 12` form, Roadmap §6.5).** A log
Calabi–Yau cycle pair `(Y, D)` with `n` boundary components over an algebraically closed field of
characteristic `≠ 2` is isomorphic as a surface pair to a complete regular toric surface if and
only if `D² + n = 12`. -/
theorem exists_toric_pairIso_iff_boundary_self_add
    {n : ℕ} [NeZero n] (P : CyclePair K n)
    (b : Module.Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    (∃ (Φ : Fan i) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete),
      Nonempty ((SurfacePair.ofToricFan K hΦ hc b).pair ≅ P.pair)) ↔
      Chow.classIntersectionNumber K P.surface
        P.boundaryLineBundleClass P.boundaryLineBundleClass + (n : ℤ) = 12 := by
  rw [P.exists_toric_pairIso_iff_hasBoundaryComplexity_zero b hi, P.hasBoundaryComplexity_iff]
  omega

end QPainleve.CyclePair
