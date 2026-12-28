/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import QPainleve.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.Algebra.Module.Submodule.RestrictScalars

/-! # Independence of primary components for unit differences -/

public section

open Polynomial Module

namespace Module.End

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : Module.End R M) {a : ι → R}

/-- A centre with unit differences from the others separates its entire
generalized eigenspace from their sum. The other centres may repeat. -/
theorem disjoint_maxGenEigenspace_iSup_of_isUnit_sub (j : ι)
    (hu : ∀ i, i ≠ j → IsUnit (a i - a j)) :
    Disjoint (T.maxGenEigenspace (a j)) (⨆ i, ⨆ _ : i ≠ j, T.maxGenEigenspace (a i)) := by
  let p (i : ι) := Ideal.span {X - C (a i)}
  have hd := Ideal.disjoint_primaryComponent_iSup_of_isCoprime (AEval' T) (p := p) j
    fun i hi ↦ ((Ideal.isCoprime_span_singleton_iff _ _).mpr
      (isCoprime_X_sub_C_of_isUnit_sub (hu i hi))).symm
  rw [iSup_subtype'] at hd ⊢
  have hr := (Submodule.disjoint_restrictScalars_iff R).mpr hd
  rw [Submodule.restrictScalars_iSup] at hr
  let E (i : ι) := ((p i).primaryComponent (AEval' T)).restrictScalars R
  have he (i : ι) : (T.maxGenEigenspace (a i)).map (AEval'.of T).toLinearMap ≤ E i := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := (T.mem_maxGenEigenspace _ _).mp hx
    unfold E p
    rw [Submodule.restrictScalars_mem, Ideal.mem_primaryComponent_span_singleton_iff]
    refine ⟨n, ?_⟩
    apply (AEval'.of T).symm.injective
    simpa [AEval'.of, Algebra.algebraMap_eq_smul_one] using hn
  have hf := Submodule.map_injective_of_injective (AEval'.of T).injective
  rw [disjoint_iff, ← hf.eq_iff, Submodule.map_inf _ (AEval'.of T).injective, Submodule.map_iSup,
    Submodule.map_bot]
  exact (hr.mono (he j) (iSup_mono fun i : {i // i ≠ j} ↦ he i)).eq_bot

/-- Pairwise unit differences suffice for independence of the corresponding
generalized eigenspaces over a commutative ring. -/
theorem iSupIndep_maxGenEigenspace_of_isUnit_sub
    (hu : Pairwise fun i j ↦ IsUnit (a i - a j)) :
    iSupIndep fun i ↦ T.maxGenEigenspace (a i) :=
  fun j ↦ T.disjoint_maxGenEigenspace_iSup_of_isUnit_sub j fun _ h ↦ hu h

end Module.End
