/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.Boundaries.Map
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

/-! # Finite local freeness of boundaries under flat pullback -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits (kernel)

universe u

namespace HomologicalComplex

/-- Finite local freeness of boundaries after flat pullback can be tested
before or after taking boundaries. -/
theorem isFiniteLocallyFree_boundaries_pullback_iff
    {X U : Scheme.{u}} {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex X.Modules c) (j : U ⟶ X) [Flat j] (i : ι) :
    isFiniteLocallyFree U (kernel
      ((((pullback j).mapHomologicalComplex c).obj K).homologyπ i)) ↔
      isFiniteLocallyFree U ((pullback j).obj (kernel (K.homologyπ i))) :=
  (isFiniteLocallyFree U).prop_iff_of_iso ((pullback j).mapBoundariesIso K i)

end HomologicalComplex
