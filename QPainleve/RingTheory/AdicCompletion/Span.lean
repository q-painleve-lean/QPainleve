/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Nakayama

/-! # Generation of a finite completion by the original module -/

public section

open Submodule

namespace AdicCompletion

/-- If the completion is finite over a coefficient algebra in which
the ideal lies in the Jacobson radical, the original elements generate it
over that algebra. The original module need not be finite or separated. -/
theorem span_range_of_eq_top_of_finite {R : Type*} [CommRing R] {I : Ideal R} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module R M] (S : Type*) [CommRing S] [Algebra R S]
    [Module S (AdicCompletion I M)] [IsScalarTower R S (AdicCompletion I M)]
    [Module.Finite S (AdicCompletion I M)] (h : I.map (algebraMap R S) ≤ Ring.jacobson S) :
    span S (Set.range (of I M)) = ⊤ := by
  apply top_unique
  apply le_of_le_smul_of_le_jacobson Module.Finite.fg_top h
  rw [← restrictScalars_le R, restrictScalars_sup, Ideal.smul_restrictScalars,
    restrictScalars_top]
  refine (range_of_sup_smul_top_eq_top hI M).ge.trans (sup_le_sup ?_ le_rfl)
  exact fun _ hx ↦ subset_span hx

end AdicCompletion
