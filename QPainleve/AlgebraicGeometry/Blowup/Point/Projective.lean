/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Smooth
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver

import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import QPainleve.AlgebraicGeometry.Blowup.Descent
import QPainleve.AlgebraicGeometry.Blowup.Exceptional.FirstKind
import QPainleve.AlgebraicGeometry.Blowup.Integral
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.NormalModel
import QPainleve.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Descent.Contraction
import TauCeti.AlgebraicGeometry.Morphisms.Epi

/-!
# Projectivity descends from a smooth point blowup

The exceptional curve of a projective point blowup has a normal projective
contraction. The contraction and the blowup projection identify the same
fibers and induce isomorphisms on sections, so their targets are isomorphic.
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IsProjectiveOver

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X] [IsNoetherian X]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

local notation "S" => Spec (CommRingCat.of k)
local notation "I[" p "]" => Scheme.Hom.ker (Scheme.fromSpecResidueField _ p)

/-- A smooth integral surface is projective over its coefficient field if its blowup
at a closed point is projective. -/
theorem of_pointBlowup (p : X) (hp : IsClosed ({p} : Set X)) :
    let : (I[p]).blowup.Over S := ⟨(I[p]).blowupToBase ≫ (X ↘ S)⟩
    (I[p]).blowup.IsProjectiveOver k → X.IsProjectiveOver k := by
  rw [X.ker_fromSpecResidueField_eq_vanishingIdeal]
  intro hOver hproj
  let := hOver
  let := hproj
  let I := IdealSheafData.vanishingIdeal
    (Closeds.mk (closure (Set.singleton p)) isClosed_closure)
  let B := I.blowup
  let E := I.comap I.blowupToBase
  let : Smooth (X ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  let : IsRegular X := IsRegular.of_smooth (X ↘ S)
  have hdim := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq (X ↘ S) 2).mp
    inferInstance).2 p hp
  have : IsRegular B := IdealSheafData.isRegular_blowup_closed_point hdim hp
  have : QuasiCompact (X ↘ S) := quasiCompact_of_compactSpace _
  have : IsIntegral B := IdealSheafData.isIntegral_blowup_closed_point (X ↘ S) hp
  have hE := IdealSheafData.isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint
    p hp hdim
  change (((I[p]).comap (I[p]).blowupToBase).IsExceptionalCurveOfFirstKind) at hE
  rw [X.ker_fromSpecResidueField_eq_vanishingIdeal] at hE
  obtain ⟨ι, _, Z, j, f, q, _, _, _, hs, hmod, _, hfiber, _, hcentre, hΓ, hZproj⟩ :=
    hE.exists_normal_model_collapsing_exceptional_curve k
  let t := j ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι k)
  let : Z.Over S := ⟨t⟩
  let : Z.IsProjectiveOver k := hZproj
  let π := I.blowupToBase
  have hπ : Set.range E.subschemeι = π ⁻¹' {p} :=
    IdealSheafData.range_subschemeι_comap_pointBlowup hp
  have hsame : f ⁻¹' {q} = π ⁻¹' {p} :=
    hfiber.trans (E.range_subschemeι.symm.trans hπ)
  have hconst : Set.Subsingleton (Set.range (E.subschemeι ≫ f)) := by
    refine (Set.subsingleton_singleton (a := q)).anti ?_
    rintro z ⟨x, rfl⟩
    change E.subschemeι x ∈ f ⁻¹' {q}
    rw [hsame, ← hπ]
    exact Set.mem_range_self x
  obtain ⟨a, ha, -⟩ := IdealSheafData.existsUnique_comp_eq_pointBlowup hp hdim f hconst
  have hf : Function.FactorsThrough π f := by
    intro x y heq
    by_cases hx : f x = q
    · have hp₁ : π x = p := Set.mem_singleton_iff.mp
        ((Set.ext_iff.mp hsame x).mp (Set.mem_singleton_iff.mpr hx))
      have hp₂ : π y = p := Set.mem_singleton_iff.mp
        ((Set.ext_iff.mp hsame y).mp (Set.mem_singleton_iff.mpr (heq.symm.trans hx)))
      exact hp₁.trans hp₂.symm
    · have hx' : f x ∈ f.isoLocus := by
        have hnot : f x ∉ f.centre := by simpa only [hcentre, Set.mem_singleton_iff] using hx
        simpa only [Scheme.Hom.centre_def, Set.mem_compl_iff, not_not, SetLike.mem_coe] using hnot
      have hy' : f y ∈ f.isoLocus := heq ▸ hx'
      exact congrArg π (f.injOn_preimage_isoLocus hx' hy' heq)
  have := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  obtain ⟨b, hb, -⟩ := f.existsUnique_comp_eq_of_universallyClosed hΓ π hf
  have hπepi : Epi π := IdealSheafData.epi_blowupToBase_point hp hdim
  have hfepi : Epi f :=
    f.epi_of_surjective_of_app_injective fun U ↦ by
      have := hΓ U
      exact (ConcreteCategory.bijective_of_isIso (f.app U)).1
  let e : X ≅ Z :=
    ⟨a, b, (cancel_epi π).mp (by rw [← Category.assoc, ha, hb, Category.comp_id]),
      (cancel_epi f).mp (by rw [← Category.assoc, hb, ha, Category.comp_id])⟩
  have : e.hom.IsOver S := ⟨(cancel_epi π).mp (by
    change π ≫ a ≫ t = π ≫ (X ↘ S)
    rw [← Category.assoc, ha]
    exact hs)⟩
  have : IsIso e.hom := e.isIso_hom
  exact of_isClosedImmersion k e.hom

end AlgebraicGeometry.Scheme.IsProjectiveOver
