/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import QPainleve.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.LinearAlgebra.Eigenspace.Aeval

/-! # Independence of primary components for unit differences -/

public section

open Polynomial Module

namespace Module.End

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : Module.End R M) {a : ι → R}

/-- A centre with unit differences from the others separates its entire
generalized eigenspace at any order from their sum. The other centres may repeat. -/
theorem disjoint_genEigenspace_iSup_of_isUnit_sub (n : ℕ∞) (j : ι)
    (hu : ∀ i, i ≠ j → IsUnit (a i - a j)) :
    Disjoint (T.genEigenspace (a j) n) (⨆ i, ⨆ _ : i ≠ j, T.genEigenspace (a i) n) := by
  let p (i : ι) := Ideal.span {X - C (a i)}
  have hd := Ideal.disjoint_primaryComponent_iSup_of_isCoprime (AEval' T) (p := p) j
    fun i hi ↦ ((Ideal.isCoprime_span_singleton_iff _ _).mpr
      (isCoprime_X_sub_C_of_isUnit_sub (hu i hi))).symm
  rw [iSup_subtype'] at hd ⊢
  have hr := (Submodule.disjoint_restrictScalars_iff R).mpr hd
  rw [Submodule.restrictScalars_iSup] at hr
  let E (i : ι) := ((p i).primaryComponent (AEval' T)).restrictScalars R
  have he (i : ι) : (T.genEigenspace (a i) n).map (AEval'.of T).toLinearMap ≤ E i := by
    rw [Submodule.map_le_iff_le_comap, genEigenspace_eq_iSup_genEigenspace_nat]
    refine iSup_le fun k ↦ ?_
    rw [genEigenspace_nat_eq_ker_aeval]
    intro x hx
    change AEval'.of T x ∈ (Ideal.span {X - C (a i)}).primaryComponent (AEval' T)
    refine (Ideal.mem_primaryComponent_span_singleton_iff _).mpr ⟨k.val, ?_⟩
    change AEval'.of T ((aeval T ((X - C (a i)) ^ k.val)) x) = 0
    rw [LinearMap.mem_ker.mp hx, map_zero]
  have hf := Submodule.map_injective_of_injective (AEval'.of T).injective
  rw [disjoint_iff, ← hf.eq_iff, Submodule.map_inf _ (AEval'.of T).injective, Submodule.map_iSup,
    Submodule.map_bot]
  exact (hr.mono (he j) (iSup_mono fun i : {i // i ≠ j} ↦ he i)).eq_bot

/-- Pairwise unit differences suffice for independence of the corresponding
generalized eigenspaces over a commutative ring. -/
theorem iSupIndep_genEigenspace_of_isUnit_sub (n : ℕ∞)
    (hu : Pairwise fun i j ↦ IsUnit (a i - a j)) :
    iSupIndep fun i ↦ T.genEigenspace (a i) n :=
  fun j ↦ T.disjoint_genEigenspace_iSup_of_isUnit_sub n j fun _ h ↦ hu h

end Module.End
