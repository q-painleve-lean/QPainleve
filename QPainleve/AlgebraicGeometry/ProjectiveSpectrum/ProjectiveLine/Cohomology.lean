/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

import QPainleve.AlgebraicGeometry.Cohomology.CartierPairing
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology

/-!
# Cohomology on a projective-line subscheme

The cohomology of a line bundle restricted to a projective-line subscheme
agrees with the cohomology of the twist of the same degree on the projective
line. In particular, first cohomology vanishes in degrees at least `-1`.
-/

public section

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

open LineBundleClass

variable {X : Scheme.{u}} {E : X.IdealSheafData}

/-- Restricting a line bundle to a projective-line subscheme and viewing it on the
ambient scheme gives the base-linear cohomology of the twist of the same degree. -/
noncomputable def cohomologyTensorPushforwardSubschemeEquivTwistingSheaf
    (E : X.IdealSheafData)
    {k : Type u} [Field k] [X.Over (Spec (.of k))]
    (e : projectiveLine k ≅ E.subscheme) [e.hom.IsOver (Spec (.of k))]
    (M : InvertibleSheaf X) (q : ℕ) :
    Cohomology (M.obj ⊗ E.pushforwardSubscheme) q ≃ₗ[k]
      Cohomology (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k))
        (intersectionNumber k (e.hom ≫ E.subschemeι) (LineBundleClass.mk M))) q := by
  let i := E.subschemeι
  let N := (Scheme.Modules.pullback i).obj M.obj
  let P := (InvertibleSheaf.pullback (e.hom ≫ i)).obj M
  let d := intersectionNumber k (e.hom ≫ i) (LineBundleClass.mk M)
  have hP : InvertibleSheaf.eulerDegree k P = d := by
    simp only [d, P, intersectionNumber_def, pullback_mk, eulerDegree_mk]
  let t := ((projectiveLine.nonempty_iso_twistingSheaf_iff k P d).mpr hP).some
  let t' := (Scheme.Modules.pullbackComp e.hom i).app M.obj ≪≫
    eqToIso (InvertibleSheaf.pullback_obj_obj (e.hom ≫ i) M).symm ≪≫ t
  exact (E.cohomologyTensorRestrictionEquiv k M q).trans <|
    (e.hom.cohomologyPullbackBaseLinearEquivOfIsIso k N q).symm.trans <|
    cohomologyBaseLinearEquivOfIso k t' q

/-- The restriction of a line bundle of degree at least `-1` to a projective-line
subscheme has no first cohomology, also when viewed as a sheaf on the ambient scheme. -/
theorem subsingleton_cohomology_one_tensor_pushforwardSubscheme_of_projectiveLine
    (M : InvertibleSheaf X) {κ : Type u} [Field κ] (e : projectiveLine κ ≅ E.subscheme)
    (hdeg : -1 ≤ intersectionNumber κ (e.hom ≫ E.subschemeι) (LineBundleClass.mk M)) :
    Subsingleton (Cohomology (M.obj ⊗ E.pushforwardSubscheme) 1) := by
  let N := (InvertibleSheaf.pullback E.subschemeι).obj M
  have h : -1 ≤ ((InvertibleSheaf.pullback e.hom).obj N).eulerDegree κ := by
    rwa [intersectionNumber_def, ← pullback_comp, pullback_mk, pullback_mk, eulerDegree_mk] at hdeg
  have hs := projectiveLine.subsingleton_cohomology_one_of_iso e N h
  refine (E.subsingleton_cohomology_tensor_pushforwardSubscheme_iff
    ((InvertibleSheaf.toFiniteLocallyFree _).obj M) 1).mpr ?_
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
  exact InvertibleSheaf.pullback_obj_obj E.subschemeι M ▸ hs

end AlgebraicGeometry.Scheme.IdealSheafData
