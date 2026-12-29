/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import QPainleve.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.LinearAlgebra.Eigenspace.PrimaryComponent

/-! # Independence of primary components for unit differences -/

public section

open Polynomial Module

namespace Module.End

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : Module.End R M) {a : ι → R}

/-- A centre with unit differences from the others separates its entire
generalized eigenspace from their sum. The orders may vary and the other centres may repeat. -/
theorem disjoint_genEigenspace_iSup_of_isUnit_sub (n : ι → ℕ∞) (j : ι)
    (hu : ∀ i, i ≠ j → IsUnit (a i - a j)) :
    Disjoint (T.genEigenspace (a j) (n j)) (⨆ i, ⨆ _ : i ≠ j, T.genEigenspace (a i) (n i)) := by
  let p (i : ι) := Ideal.span {X - C (a i)}
  have hd := QPainleve.disjoint_primaryComponent_iSup_of_isCoprime (AEval' T) (p := p) j
    fun i hi ↦ ((Ideal.isCoprime_span_singleton_iff _ _).mpr
      (isCoprime_X_sub_C_of_isUnit_sub (hu i hi))).symm
  rw [iSup_subtype'] at hd ⊢
  have hr := (Submodule.disjoint_restrictScalars_iff R).mpr hd
  rw [Submodule.restrictScalars_iSup] at hr
  let E (i : ι) := ((p i).primaryComponent (AEval' T)).restrictScalars R
  have he (i : ι) : (T.genEigenspace (a i) (n i)).map (AEval'.of T).toLinearMap ≤ E i := by
    simpa only [E, p, restrictScalars_primaryComponent_aeval'] using
      Submodule.map_mono (f := (AEval'.of T).toLinearMap)
        ((T.genEigenspace (a i)).monotone (show n i ≤ ⊤ from le_top))
  have hf := Submodule.map_injective_of_injective (AEval'.of T).injective
  rw [disjoint_iff, ← hf.eq_iff, Submodule.map_inf _ (AEval'.of T).injective, Submodule.map_iSup,
    Submodule.map_bot]
  exact (hr.mono (he j) (iSup_mono fun i : {i // i ≠ j} ↦ he i)).eq_bot

/-- Pairwise unit differences suffice for independence of the corresponding
generalized eigenspaces over a commutative ring. -/
theorem iSupIndep_genEigenspace_of_isUnit_sub (n : ι → ℕ∞)
    (hu : Pairwise fun i j ↦ IsUnit (a i - a j)) :
    iSupIndep fun i ↦ T.genEigenspace (a i) (n i) :=
  fun j ↦ T.disjoint_genEigenspace_iSup_of_isUnit_sub n j fun _ h ↦ hu h

end Module.End
