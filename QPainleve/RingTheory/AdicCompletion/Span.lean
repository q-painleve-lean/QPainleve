/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.AdicCompletion.Basic

/-! # Generation of a finite completion by the original module -/

public section

open Submodule

namespace AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R} (B M : Type*) [CommRing B]
    [Algebra R B] [AddCommGroup M] [Module R M] [Module B (AdicCompletion I M)]
    [IsScalarTower R B (AdicCompletion I M)] [Module.Finite B (AdicCompletion I M)]

/-- If the completion is finite over a coefficient algebra in which
the ideal lies in the Jacobson radical, the original vectors generate
the completion over that algebra. No finiteness of the original module
is required. -/
theorem span_range_of_eq_top_of_le_jacobson (hI : I.FG)
    (hj : I.map (algebraMap R B) ≤ Ring.jacobson B) :
    span B (Set.range (of I M)) = ⊤ := by
  apply top_unique
  refine le_of_le_smul_of_le_jacobson (Module.finite_def.mp inferInstance) hj ?_
  rw [top_le_iff, ← restrictScalars_eq_top_iff R, restrictScalars_sup,
    restrictScalars_map_smul_eq, restrictScalars_top]
  refine top_unique ((range_of_sup_smul_top_eq_top hI M).ge.trans (sup_le_sup_right ?_ _))
  rintro _ ⟨x, rfl⟩
  exact subset_span (Set.mem_range_self x)

end AdicCompletion
