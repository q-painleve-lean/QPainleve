/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Spectrum.Prime.Geometric.Basic
import TauCeti.RingTheory.Spectrum.Prime.RingHom

/-! # Testing the unit ideal over a base algebra -/

public section

universe u

/-- An extended ideal is the unit ideal exactly when it vanishes at no
geometric point of the test algebra. -/
theorem Ideal.map_eq_top_iff_forall_geometric {R : Type*} [CommRing R] (I : Ideal R)
    (S : Type u) [CommRing S] [Algebra R S] :
    Ideal.map (algebraMap R S) I = ⊤ ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
        [IsScalarTower R S K], ¬ I ≤ RingHom.ker (algebraMap R K) := by
  rw [Ideal.map_eq_top_iff_forall_comap_notMem_zeroLocus]
  refine Set.range_subset_iff.symm.trans ((PrimeSpectrum.range_comap_subset_iff_forall_geometric
    (algebraMap R S) (PrimeSpectrum.zeroLocus (I : Set R))ᶜ
    (fun _ _ _ g ↦ ¬ I ≤ RingHom.ker g) ?_).trans ?_)
  · intro K _ _ g p hp
    rw [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, hp]
  constructor
  · intro h K _ _ _ _ _
    rw [IsScalarTower.algebraMap_eq R S K]
    exact h K (algebraMap S K)
  · intro h K _ _ g
    let := g.toAlgebra
    let := (g.comp (algebraMap R S)).toAlgebra
    let : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact h K
