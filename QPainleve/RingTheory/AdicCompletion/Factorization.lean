/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.RingTheory.AdicCompletion.Separated
import TauCeti.LinearAlgebra.Quotient.Lift

/-!
# Factoring through a projection by one lattice test

Suppose a scalar defining the adic topology is invertible on the
ambient modules. A linear map carrying the preimage of a submodule
into a separated lattice kills the kernel of the projection. Thus
a single bound detects factorization, even for a nonsplit surjection.
-/

public section

open Submodule
open scoped Pointwise

namespace LinearMap

variable {R S V M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module S V] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    {r : R} {z : Sˣ} (hz : (z : S) = algebraMap R S r)
    {π : V →ₗ[S] M} {b : V →ₗ[S] N}
    {K : Submodule R N} (hK : IsHausdorff (Ideal.span {r}) K)

include hz hK in
/-- A linear subspace lying in an adically separated submodule vanishes
if the defining element is a unit on the ambient space. -/
theorem eq_zero_of_range_subset_isHausdorff (h : Set.range b ⊆ K) : b = 0 := by
  ext x
  apply (mem_bot R).mp
  rw [← iInf_zpow_smul_eq_bot hz hK, mem_iInf]
  intro n
  refine (mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨b ((z ^ n)⁻¹ • x), h (Set.mem_range_self _), ?_⟩
  rw [b.map_smul_of_tower, smul_inv_smul]

include hz hK in
/-- A single bound on the preimage of a set containing zero detects a
unique map on the quotient. Only the target bound needs separation. -/
theorem existsUnique_comp_eq_of_mapsTo_preimage (hp : Function.Surjective π)
    {L : Set M} (hL : 0 ∈ L) (h : Set.MapsTo b (π ⁻¹' L) K) :
    ∃! c : M →ₗ[S] N, c.comp π = b ∧ Set.MapsTo c L K := by
  have he : b.comp (ker π).subtype = 0 := by
    refine eq_zero_of_range_subset_isHausdorff hz hK ?_
    rintro _ ⟨x, rfl⟩
    exact h (show π x ∈ L by rw [mem_ker.mp x.property]; exact hL)
  obtain ⟨c, hc, hu⟩ := (existsUnique_comp_eq_iff_ker_le b π hp).mpr
    (le_ker_iff_comp_subtype_eq_zero.mpr he)
  refine ⟨c, ⟨hc, ?_⟩, fun _ hd ↦ hu _ hd.1⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hp y
  rw [← comp_apply, hc]
  exact h hy

end LinearMap
