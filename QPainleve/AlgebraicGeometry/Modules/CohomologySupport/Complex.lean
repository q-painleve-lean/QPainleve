/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Flat

/-! # Termwise flat pullback and cohomology support -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

open DerivedCategory

namespace AlgebraicGeometry.Scheme.Modules

universe w

variable {X Y : Scheme.{u}}

/-- Flat pullback pulls back the support of the cohomology sheaves degree by degree. -/
@[simp] theorem stalkSupport_homology_map_pullback {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex X.Modules c)
    (f : Y ⟶ X) [Flat f] (i : ι) :
    ((((pullback f).mapHomologicalComplex c).obj K).homology i).stalkSupport =
      f ⁻¹' (K.homology i).stalkSupport := by
  have e : (((pullback f).mapHomologicalComplex c).obj K).homology i ≅
      (pullback f).obj (K.homology i) :=
    ((pullback f).mapHomologicalComplexCompHomologyFunctorIso c i).app K
  rw [stalkSupport_eq_of_iso e, stalkSupport_pullback_of_flat]

/-- A flat test map kills a complex precisely when it avoids its cohomology support. -/
theorem acyclic_map_pullback_iff [HasDerivedCategory.{w} X.Modules]
    (K : CochainComplex X.Modules ℤ) (f : Y ⟶ X) [Flat f] :
    (((pullback f).mapHomologicalComplex (.up ℤ)).obj K).Acyclic ↔
      Disjoint (cohomologySupport (Q.obj K)) (Set.range f) := by
  rw [← Set.preimage_eq_empty_iff, cohomologySupport_def, Set.preimage_iUnion,
    Set.iUnion_eq_empty]
  exact forall_congr' fun i ↦ by
    have e' : (homologyFunctor X.Modules i).obj (Q.obj K) ≅ K.homology i :=
      (homologyFunctorFactors X.Modules i).app K
    rw [HomologicalComplex.exactAt_iff_isZero_homology, ← stalkSupport_eq_empty_iff,
      stalkSupport_homology_map_pullback, stalkSupport_eq_of_iso e']

end AlgebraicGeometry.Scheme.Modules
