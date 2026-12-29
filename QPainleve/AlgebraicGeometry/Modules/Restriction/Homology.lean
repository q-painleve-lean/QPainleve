/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict

/-! # Local vanishing in an individual cohomological degree -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u v v'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]

/-- Vanishing of a single cohomology sheaf is local on an open cover. -/
theorem isZero_homology_iff_of_iSup_eq_top
    {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    [∀ i, HasDerivedCategory.{v'} (U i).toScheme.Modules] (K : DerivedCategory X.Modules)
    (n : ℤ) :
    IsZero ((homologyFunctor X.Modules n).obj K) ↔
      ∀ i, IsZero ((homologyFunctor (U i).toScheme.Modules n).obj
        ((U i).ι.derivedRestrict.obj K)) := by
  rw [Scheme.Modules.isZero_iff_of_iSup_eq_top U hU]
  refine forall_congr' fun i ↦ ?_
  exact (((Scheme.Modules.restrictFunctor
    (U i).ι).mapDerivedCategoryCompHomologyFunctorIso n).app K).isZero_iff.symm

end AlgebraicGeometry.Scheme.Modules
