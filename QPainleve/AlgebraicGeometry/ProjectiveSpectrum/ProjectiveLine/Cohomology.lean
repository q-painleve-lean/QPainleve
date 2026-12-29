/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.DegreeZero
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.TwistingSheaf.Basic
import QPainleve.AlgebraicGeometry.Cohomology.CartierPairing
import QPainleve.AlgebraicGeometry.Cohomology.Free
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology

/-!
# Cohomology of projective lines and their restrictions

On a scheme isomorphic to a projective line over a field, the structure sheaf
has vanishing first cohomology. For an isomorphism over the field, the space
of sections of a trivial bundle has dimension equal to its rank.

The cohomology of a line bundle restricted to a projective-line subscheme
agrees with the cohomology of the twist of the same degree on the projective
line. In particular, first cohomology vanishes in degrees at least `-1`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

/-- The structure sheaf of a scheme isomorphic to a projective line has
no first cohomology. The isomorphism need not respect a given base. -/
theorem subsingleton_cohomology_one_unit_of_iso {K : Type u} [Field K]
    {Y : Scheme.{u}} (e : projectiveLine K ≅ Y) :
    Subsingleton (Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) := by
  apply (subsingleton_cohomology_congr (InvertibleSheaf.trivialObjIsoUnit Y) 1).mp
  apply projectiveLine.subsingleton_cohomology_one_of_iso e (InvertibleSheaf.trivial Y)
  rw [InvertibleSheaf.eulerDegree_congr K (InvertibleSheaf.pullbackTrivialObjIso e.hom),
    InvertibleSheaf.eulerDegree_trivial]
  exact neg_nonpos.mpr zero_le_one

/-- A trivial bundle of rank indexed by I on a projective line has
precisely that many independent sections. -/
theorem finrank_cohomology_zero_of_iso_free {K : Type u} [Field K]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] (e : projectiveLine K ≅ Y)
    [e.hom.IsOver (Spec (.of K))] {I : Type u} [Finite I]
    {M : Y.Modules} (h : M ≅ SheafOfModules.free I) :
    Module.finrank K (Cohomology M 0) = Nat.card I := by
  rw [finrank_cohomology_free K h, ← e.hom.finrank_cohomology_trivial_of_isIso K,
    projectiveLine.finrank_cohomology_zero_trivial, mul_one]

end TauCeti.AlgebraicGeometry.projectiveLine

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

/-- A restriction of degree at least minus one has only degree-zero cohomology,
of dimension one plus its degree. -/
theorem hasCohomologyInDegreeZero_of_projectiveLine_of_le
    {k : Type u} [Field k] [X.Over (Spec (.of k))]
    (L : InvertibleSheaf X) (e : projectiveLine k ≅ E.subscheme) [e.hom.IsOver (Spec (.of k))]
    (h : -1 ≤ intersectionNumber k E.subschemeι (LineBundleClass.mk L)) :
    HasCohomologyInDegreeZero k (L.obj ⊗ E.pushforwardSubscheme)
      (intersectionNumber k E.subschemeι (LineBundleClass.mk L) + 1).toNat := by
  let t := E.cohomologyTensorPushforwardSubschemeEquivTwistingSheaf e L
  refine ⟨Module.Finite.equiv (t 0).symm, (t 0).finrank_eq.trans ?_, fun n ↦ ?_⟩
  · rw [projectiveLine.finrank_cohomology_twistingSheaf,
      intersectionNumber_comp_of_isIso e.hom HomIsOver.comp_over]
    exact projectiveLine.twistingSheafCohomologyRankFormula_zero _
  · apply (t (n + 1)).toEquiv.subsingleton_congr.mpr
    rw [← Module.finrank_zero_iff (R := k), projectiveLine.finrank_cohomology_twistingSheaf,
      intersectionNumber_comp_of_isIso e.hom HomIsOver.comp_over]
    cases n with
    | zero =>
      rw [projectiveLine.twistingSheafCohomologyRankFormula_one]
      omega
    | succ => exact projectiveLine.twistingSheafCohomologyRankFormula_succ_succ _ _

/-- This includes the acyclic degree `-1` case, as well as all nonnegative degrees. -/
theorem hasCohomologyInDegreeZero_of_projectiveLine
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {I : X.IdealSheafData}
    (L : InvertibleSheaf X) (e : projectiveLine k ≅ I.subscheme) [e.hom.IsOver (Spec (.of k))]
    {d : ℕ} (h : intersectionNumber k I.subschemeι (LineBundleClass.mk L) = (d : ℤ) - 1) :
    HasCohomologyInDegreeZero k (L.obj ⊗ I.pushforwardSubscheme) d := by
  have H := hasCohomologyInDegreeZero_of_projectiveLine_of_le L e (by rw [h]; omega)
  simpa [h] using H

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry.projectiveLine

/-- The arithmetic Euler characteristic of the projective line is one.
The free sheaf is the simp normal form of the trivial line bundle. -/
@[simp] theorem eulerCharBelow_free_punit (k : Type u) [Field k] :
    AlgebraicGeometry.Scheme.Modules.eulerCharBelow k (projectiveLine k)
      (SheafOfModules.free PUnit) 2 = 1 := by
  rw [← InvertibleSheaf.trivial_obj,
    eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k
      (bijective_baseRingToGlobalSections k).surjective, genus_eq_zero, Nat.cast_zero, sub_zero]

end TauCeti.AlgebraicGeometry.projectiveLine
