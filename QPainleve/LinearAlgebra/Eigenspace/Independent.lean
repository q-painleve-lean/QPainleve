/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.LinearAlgebra.Eigenspace.PrimaryComponent
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.Algebra.Module.Submodule.RestrictScalars

/-! # Independence of primary components for unit differences -/

public section

open Polynomial Module

/-- Pairwise unit differences suffice for independence of the corresponding
generalized eigenspaces, even over rings with nilpotents and on modules
with torsion. -/
theorem Module.End.iSupIndep_maxGenEigenspace_of_isUnit_sub {R M ι : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] (T : Module.End R M) {a : ι → R}
    (hu : Pairwise fun i j ↦ IsUnit (a i - a j)) :
    iSupIndep fun i ↦ T.maxGenEigenspace (a i) := by
  let p (i : ι) := Ideal.span {X - C (a i)}
  have hi : iSupIndep fun i ↦ (p i).primaryComponent (AEval' T) :=
    Ideal.iSupIndep_primaryComponent_of_pairwise_isCoprime fun _ _ h ↦
      (Ideal.isCoprime_span_singleton_iff _ _).mpr (isCoprime_X_sub_C_of_isUnit_sub (hu h))
  have hr := (Submodule.iSupIndep_restrictScalars_iff R).mpr hi
  simp only [p, Module.End.restrictScalars_primaryComponent_aeval'] at hr
  exact (iSupIndep_map_orderIso_iff (Submodule.orderIsoMapComap (AEval'.of T))).mp hr
