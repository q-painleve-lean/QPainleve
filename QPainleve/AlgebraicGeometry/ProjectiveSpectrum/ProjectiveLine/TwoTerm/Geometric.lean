/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Fiber.BaseChange
public import QPainleve.RingTheory.FittingIdeal.Kernel
import QPainleve.RingTheory.Spectrum.Prime.Geometric.Basic
import TauCeti.RingTheory.FittingIdeal.BaseChange

/-! # Rank and degree on the closed solution locus -/

public section

open CategoryTheory Module AlgebraicGeometry TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] {E F : FiniteLocallyFreeSheaf (projectiveLine R)}
    {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Module.Projective R P] [Module.Projective R Q]

local notation "G(" K ")" => pullback (baseChangeProjection R K)
local notation "C(" d ")" => Dual R P ⧸ LinearMap.range (LinearMap.dualMap d)

/-- Suppose that whenever the linear system has a nonzero solution at a
geometric point over the test algebra, the bundles become isomorphic there.
Their ranks and degrees then agree at every point of the test algebra where
the zeroth Fitting ideal of the dual cokernel vanishes. -/
theorem fiberRank_eq_and_fiberDegree_eq_of_fittingIdeal_le
    (d : P →ₗ[R] Q) (S : Type u) [CommRing S] [Algebra R S]
    (hi : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], Nontrivial (LinearMap.ker (d.baseChange K)) →
        Nonempty ((G(K)).obj E.obj ≅ (G(K)).obj F.obj))
    (q : PrimeSpectrum S)
    (hq : fittingIdeal R C(d) 0 ≤ (PrimeSpectrum.comap (algebraMap R S) q).asIdeal) :
    let p := PrimeSpectrum.comap (algebraMap R S) q
    fiberRank E p = fiberRank F p ∧ fiberDegree E p = fiberDegree F p := by
  let U := {p : PrimeSpectrum R | fittingIdeal R C(d) 0 ≤ p.asIdeal →
    fiberRank E p = fiberRank F p ∧ fiberDegree E p = fiberDegree F p}
  suffices Set.range (PrimeSpectrum.comap (algebraMap R S)) ⊆ U from
    this (Set.mem_range_self q) hq
  apply (PrimeSpectrum.range_comap_subset_iff_forall_geometric (algebraMap R S) U
    (fun K _ _ g ↦ PrimeSpectrum.comap g (⊥ : PrimeSpectrum K) ∈ U) (by
      intro K _ _ g p hp
      rw [show p = PrimeSpectrum.comap g (⊥ : PrimeSpectrum K) from PrimeSpectrum.ext hp])).mpr
  intro K _ _ g
  let := g.toAlgebra
  let := (g.comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  change fittingIdeal R C(d) 0 ≤ RingHom.ker (algebraMap R K) → _
  intro h
  have hn : 0 < finrank K (LinearMap.ker (d.baseChange K)) := by
    rw [LinearMap.finrank_ker_baseChange_eq_finrank_coker_dualMap,
      ← fittingIdeal_map_eq_bot_iff_lt_finrank, Ideal.map_eq_bot_iff_le_ker]
    exact h
  obtain ⟨i⟩ := hi K (Module.nontrivial_of_finrank_pos hn)
  let B := FiniteLocallyFreeSheaf.pullback (baseChangeProjection R K)
  have e : (B.obj E).obj ≅ (B.obj F).obj := by
    simpa only [B, FiniteLocallyFreeSheaf.pullback_obj_obj] using i
  change fiberRank E (PrimeSpectrum.comap (algebraMap R K) ⊥) = _ ∧
    fiberDegree E (PrimeSpectrum.comap (algebraMap R K) ⊥) = _
  rw [← fiberRank_pullback E, ← fiberDegree_pullback E, fiberRank_eq_of_iso e,
    fiberDegree_eq_of_iso e, fiberRank_pullback, fiberDegree_pullback]
  exact ⟨rfl, rfl⟩

end TauCeti.AlgebraicGeometry.projectiveLine
