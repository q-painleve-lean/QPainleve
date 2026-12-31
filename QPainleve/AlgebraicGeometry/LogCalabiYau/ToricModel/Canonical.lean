/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LogCalabiYau.CyclePair
public import QPainleve.AlgebraicGeometry.LogCalabiYau.ToricModel.Basic
public import QPainleve.AlgebraicGeometry.LogCalabiYau.ToricModel.Rationality
public import QPainleve.AlgebraicGeometry.Modules.Differentials.Canonical

import QPainleve.AlgebraicGeometry.Blowup.Tower.Nodal.Canonical
import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Canonical
import QPainleve.Geometry.Toric.Algebraic.Surface.Logarithmic.InternalBlowup
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

/-!
# Anticanonical boundaries from toric presentations

Internal blowups preserve the anticanonical class of the strict boundary,
and a nodal tower detects the anticanonical condition on its original pair.
Thus the condition holds on the surface of a toric presentation, even
when some ordered internal centers are infinitely near.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.HasToricPresentation.canonicalClass`: a nodal Cartier
  boundary admitting a toric presentation is anticanonical.
* `QPainleve.SurfacePair.canonicalClass_of_hasToricPresentation` and
  `QPainleve.SurfacePair.boundaryLineBundleClass_eq_canonical_inv_of_hasToricPresentation`.
* `QPainleve.NumberedSurfacePair.toCyclePairOfHasToricPresentation`: upgrades any torically
  presentable `NumberedSurfacePair` to a `CyclePair`.
-/

public section

open AlgebraicGeometry CategoryTheory Module QPainleve TauCeti.AlgebraicGeometry.BlowupTower
open TauCeti.AlgebraicGeometry TauCeti.Toric Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {K : Type u} [Field K] [PerfectField K]
  {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {b : Basis (Fin 2) ℤ N}
  {X : Scheme} [X.Over (Spec (.of K))] [IsIntegral X] [IsNoetherian X]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))] {D : X.IdealSheafData}

local notation "S" => Spec (CommRingCat.of K)

/-- A nodal Cartier boundary with a toric presentation is anticanonical. -/
theorem HasToricPresentation.canonicalClass (h : D.HasToricPresentation (X ↘ S) b i)
    (hD : D.IsEffectiveCartier) (hN : AtWorstNodalOfRelativeDimensionOne (D.subschemeι ≫ X ↘ S)) :
    LineBundleClass.mk hD.toInvertibleSheaf =
      LineBundleClass.mk (Scheme.canonicalBundle K X 2) := by
  obtain ⟨n, ⟨Φ, hΦ, hc, rays, c, m, Y, T, hT, e, he, hB⟩⟩ := (hasToricPresentation_iff ..).mp h
  let := hc.nonempty_cones
  let A := Fan.internalBlowupTower K b rays c
  let : A.1.Over S := ⟨A.2.toTower.toBase ≫ (Φ.finiteFanScheme K) ↘ S⟩
  let : SmoothOfRelativeDimension 2 ((Φ.finiteFanScheme K) ↘ S) :=
    hΦ.smoothOfRelativeDimension_finiteFanScheme K b
  let : SmoothOfRelativeDimension 2 (A.1 ↘ S) := by
    exact (Fan.isClosedPointTower_internalBlowupTower K b rays c).smoothOfRelativeDimension _
  have hStructure : A.1 ↘ S = A.2.toTower.toBase ≫ (Φ.finiteFanSchemeToSpec K) :=
    congrArg (A.2.toTower.toBase ≫ ·) (Φ.finiteFanScheme_over K)
  have he' : e.hom ≫ T.toBase ≫ X ↘ S = A.1 ↘ S := he.trans hStructure.symm
  let hF : A.2.boundaryι.ker.IsEffectiveCartier :=
    hB ▸ (hT.radical_comap_toBase hD hN).1.comap e.hom
  let hBase := Φ.isEffectiveCartier_boundaryIdealSheaf K hΦ
  exact (hT.canonicalClass_radical_comap_toBase_iff_of_iso hD hN e he' hF hB).mp
    (Fan.canonicalClass_internalBlowupTower K b rays c hΦ hBase hF
      (Φ.canonicalClass_boundaryIdeal K hΦ hc b hBase))

end AlgebraicGeometry.Scheme.IdealSheafData

namespace QPainleve

universe u

variable {K : Type u} [Field K] [PerfectField K]
  {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {b : Basis (Fin 2) ℤ N}

/-- The prestable boundary of a surface pair admitting a toric presentation is anticanonical. -/
theorem SurfacePair.canonicalClass_of_hasToricPresentation
    (P : SurfacePair K) [PrestableFamily (P.boundary ↘ Spec (.of K))]
    (h : P.HasToricPresentation b i) :
    LineBundleClass.mk P.isEffectiveCartier_boundaryIdeal.toInvertibleSheaf =
      LineBundleClass.mk (Scheme.canonicalBundle K P.surface 2) :=
  h.canonicalClass P.isEffectiveCartier_boundaryIdeal P.boundaryIdeal_nodal

/-- The boundary line bundle class of a prestable surface pair admitting a toric presentation is
`-K_X`. -/
theorem SurfacePair.boundaryLineBundleClass_eq_canonical_inv_of_hasToricPresentation
    (P : SurfacePair K) [PrestableFamily (P.boundary ↘ Spec (.of K))]
    (h : P.HasToricPresentation b i) :
    P.boundaryLineBundleClass = (LineBundleClass.mk (Scheme.canonicalBundle K P.surface 2))⁻¹ :=
  congrArg Inv.inv (P.canonicalClass_of_hasToricPresentation h)

/-- Any numbered surface pair over a separably closed perfect field that admits a toric
presentation is automatically a log Calabi–Yau `CyclePair` (rational with anticanonical
boundary). -/
noncomputable abbrev NumberedSurfacePair.toCyclePairOfHasToricPresentation [IsSepClosed K]
    {n : ℕ} [NeZero n] (P : NumberedSurfacePair K n) (h : P.HasToricPresentation b i) :
    CyclePair K n where
  toNumberedSurfacePair := P
  rational := P.isRationalOver_of_hasToricPresentation h
  anticanonical := P.canonicalClass_of_hasToricPresentation h

end QPainleve
