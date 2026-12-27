/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Smooth
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

import QPainleve.AlgebraicGeometry.Blowup.Integral
import QPainleve.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Castelnuovo

/-!
# Projectivity descends from a smooth point blowup

Castelnuovo's theorem contracts the exceptional curve of a projective point blowup
to a point of a projective scheme. The contraction and the blowup projection collapse
the same curve, so their targets are isomorphic.
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IsProjectiveOver

universe u

variable {k : Type u} [Field k]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

local notation "S" => Spec (CommRingCat.of k)
local notation "I[" p "]" => Scheme.Hom.ker (Scheme.fromSpecResidueField _ p)

/-- A smooth integral surface is projective over its coefficient field if its blowup
at a closed point is projective. -/
theorem of_pointBlowup (p : X) (hp : IsClosed ({p} : Set X)) :
    let : (I[p]).blowup.Over S := ⟨(I[p]).blowupToBase ≫ (X ↘ S)⟩
    (I[p]).blowup.IsProjectiveOver k → X.IsProjectiveOver k := by
  intro hOver hproj
  let := hOver
  let := hproj
  let : Smooth (X ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  let : IsRegular X := IsRegular.of_smooth (X ↘ S)
  have hdim := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq (X ↘ S) 2).mp
    inferInstance).2 p hp
  have : IsIntegral (I[p]).blowup := X.ker_fromSpecResidueField_eq_vanishingIdeal p ▸
    IdealSheafData.isIntegral_blowup_closed_point (X ↘ S) hp
  have hE := IdealSheafData.isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint
    p hp hdim
  obtain ⟨a₀, ha⟩ := Scheme.IsProjectiveOver.exists_isAmple k (I[p]).blowup
  let a := LineBundleClass.mk a₀
  obtain ⟨Z, c, g, q, _, hZproj, hg, hq, hc, hfib, -, -⟩ :=
    hE.exists_contraction_of_isAmple ((I[p]).blowup ↘ S) ha
  have hfib' : c ⁻¹' {q} = (I[p]).blowupToBase ⁻¹' {p} := by
    rw [← Scheme.Hom.coe_support_comap_ker_fromSpecResidueField c hq, hfib,
      Scheme.Hom.coe_support_comap_ker_fromSpecResidueField _ hp]
  obtain ⟨e, he, -⟩ :=
    IdealSheafData.existsUnique_iso_blowupToBase_of_isContraction hp hdim c hc hfib'
  let : Z.Over S := ⟨g⟩
  let : Z.IsProjectiveOver k := hZproj
  have : e.inv.IsOver S := ⟨by
    rw [Iso.inv_comp_eq, ← cancel_epi c, reassoc_of% he]
    exact hg⟩
  exact of_isClosedImmersion k e.inv

end AlgebraicGeometry.Scheme.IsProjectiveOver
