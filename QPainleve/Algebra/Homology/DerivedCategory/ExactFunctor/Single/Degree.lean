/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import QPainleve.Algebra.Homology.DerivedCategory.Homology.SingleDegree

/-! # Single-degree objects under a faithful exact functor -/

public section

open CategoryTheory Limits DerivedCategory

universe w w'

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Faithful]

/-- A faithful exact functor detects concentration in one degree.
The test on the surviving object may be any isomorphism-invariant
property in the target category. -/
theorem exists_iso_singleFunctor_mapDerivedCategory_obj_iff
    (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms] (K : DerivedCategory C) (j : ℤ) :
    (∃ L, P L ∧ Nonempty (F.mapDerivedCategory.obj K ≅ (singleFunctor D j).obj L)) ↔
      ∃ M, P (F.obj M) ∧ Nonempty (K ≅ (singleFunctor C j).obj M) :=
  F.exists_iso_singleFunctor_iff_of_homology (K := K) (L := F.mapDerivedCategory.obj K) j
    (fun i _ ↦ F.isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff K i)
    ((F.mapDerivedCategoryCompHomologyFunctorIso j).app K) P

end CategoryTheory.Functor
