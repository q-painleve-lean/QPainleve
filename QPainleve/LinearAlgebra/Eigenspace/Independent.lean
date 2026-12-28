/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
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
  let E (i : ι) := ((p i).primaryComponent (AEval' T)).restrictScalars R
  have he (i : ι) : (T.maxGenEigenspace (a i)).map (AEval'.of T).toLinearMap ≤ E i := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := (T.mem_maxGenEigenspace _ _).mp hx
    unfold E p
    rw [Submodule.restrictScalars_mem,
      Ideal.mem_primaryComponent_span_singleton_iff]
    refine ⟨n, ?_⟩
    apply (AEval'.of T).symm.injective
    simpa [AEval'.of, Algebra.algebraMap_eq_smul_one] using hn
  rw [iSup_subtype']
  have hd : Disjoint (E j) (⨆ i : {i // i ≠ j}, E i) := by
    unfold E
    rw [← Submodule.restrictScalars_iSup, Submodule.disjoint_restrictScalars_iff]
    refine Submodule.disjoint_def.mpr fun x hx hx' ↦ ?_
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem _ _ _).mp hx
    obtain ⟨s, hs⟩ := Ideal.exists_mem_torsionBySet_prod_of_mem_iSup_primaryComponent hx'
    refine Submodule.disjoint_def.mp (Submodule.disjoint_torsionBySet_ideal
      (Ideal.sup_multiset_prod_eq_top fun q hq ↦ ?_)) x hn hs
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hq
    exact ((Ideal.isCoprime_span_singleton_iff _ _).mpr
      (isCoprime_X_sub_C_of_isUnit_sub (hu i i.property))).symm.pow_left.sup_eq
  refine Submodule.disjoint_def.mpr fun x hx hx' ↦ (AEval'.of T).injective ?_
  rw [map_zero]
  refine Submodule.disjoint_def.mp hd _ (he j (Submodule.mem_map_of_mem hx)) ?_
  apply iSup_mono (fun i : {i // i ≠ j} ↦ he i)
  rw [← Submodule.map_iSup]
  exact Submodule.mem_map_of_mem hx'

/-- Pairwise unit differences suffice for independence of the corresponding
generalized eigenspaces over a commutative ring. -/
theorem iSupIndep_maxGenEigenspace_of_isUnit_sub
    (hu : Pairwise fun i j ↦ IsUnit (a i - a j)) :
    iSupIndep fun i ↦ T.maxGenEigenspace (a i) :=
  fun j ↦ T.disjoint_maxGenEigenspace_iSup_of_isUnit_sub j fun _ h ↦ hu h

end Module.End
