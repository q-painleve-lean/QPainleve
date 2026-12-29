/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Higher.Fiber
public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Acyclic
public import TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Basic

/-! # Direct image of a sheaf supported over a single point -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

open DerivedCategory

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] (M : X.Modules)

/-- If the derived direct image of a sheaf vanishes, all of its cohomology vanishes. -/
theorem subsingleton_cohomology_of_isZero_totalDirectImage
    (h : IsZero (f.totalDirectImage.obj ((singleFunctor X.Modules 0).obj M))) (q : ℕ) :
    Subsingleton (Cohomology M q) := by
  have H := ((pushforward f).isZero_rightDerivedFunctor_singleFunctor_obj_iff M).mp h
  have h₀ := (f.higherDirectImageZeroIso.app M).isZero_iff.mp (H 0)
  exact AddCommGrpCat.isZero_iff_subsingleton.mp
    ((f.cohomologyPushforwardIsoOfIsZeroHigherDirectImage M (fun n ↦ H (n + 1)) q).isZero_iff.mp
      ((cohomologyFunctor Y q).map_isZero h₀))

/-- If the closure of the support lies in a single fiber, the derived direct
image vanishes if and only if all cohomology groups vanish. -/
theorem isZero_totalDirectImage_iff_of_closure_stalkSupport_subset_fiber
    {y : Y} (h : closure M.stalkSupport ⊆ f ⁻¹' {y}) :
    IsZero (f.totalDirectImage.obj ((singleFunctor X.Modules 0).obj M)) ↔
      ∀ q : ℕ, Subsingleton (Cohomology M q) := by
  refine ⟨f.subsingleton_cohomology_of_isZero_totalDirectImage M, fun hc ↦ ?_⟩
  exact ((pushforward f).isZero_rightDerivedFunctor_singleFunctor_obj_iff M).mpr fun q ↦
    f.isZero_higherDirectImage_of_closure_stalkSupport_subset_fiber M h q (hc q)

end AlgebraicGeometry.Scheme.Hom
