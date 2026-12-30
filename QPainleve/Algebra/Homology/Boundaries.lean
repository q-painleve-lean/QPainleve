/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Homology.Boundaries

/-! # The short exact sequence from cycles to boundaries -/

public section

open CategoryTheory

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}

/-- The differential onto boundaries has the cycles as kernel. -/
theorem shortExact_mk_iCycles_toBoundaries (K : HomologicalComplex C c)
    {i j : ι} (h : c.Rel i j) :
    (ShortComplex.mk (K.iCycles i) (K.toBoundaries i j) (K.iCycles_toBoundaries i j)).ShortExact :=
  have := K.epi_toBoundaries h
  ⟨ShortComplex.exact_of_g_is_cokernel _ (K.toBoundariesIsCokernel h)⟩

end HomologicalComplex
