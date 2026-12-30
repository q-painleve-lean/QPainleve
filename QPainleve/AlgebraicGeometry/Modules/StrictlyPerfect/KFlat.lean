/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.StrictlyPerfect.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Total

/-! # Strictly perfect complexes are K-flat -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

/-- A strictly perfect complex is bounded with flat terms, so it computes
derived tensor products without further resolution. -/
theorem isStrictlyPerfect.isKFlat {X : Scheme} {P : CochainComplex X.Modules ℤ}
    (hP : isStrictlyPerfect X P) : P.IsKFlat := by
  obtain ⟨hb, ht⟩ := (isStrictlyPerfect_iff _).mp hP
  obtain ⟨a, b, _, _⟩ := (CochainComplex.bounded_iff _ _).mp hb
  have (i : ℤ) : Limits.PreservesLimits (tensorLeft (P.X i)) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isFiniteLocallyFree (P.X i) (ht i)
  exact P.isKFlat_of_bounded_flat a b

end AlgebraicGeometry.Scheme.Modules
