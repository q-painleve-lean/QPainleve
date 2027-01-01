/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.LinearAlgebra.Quotient.Lift

/-!
# Factoring through a projection by one lattice test

Suppose the defining ideal extends to the unit ideal over the
ambient algebra. A linear map carrying the preimage of a submodule
into a separated lattice kills the kernel of the projection. Thus
a single bound detects factorization, even for a nonsplit surjection.
-/

public section

open Submodule

variable {R S N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    {I : Ideal R} (hI : I.map (algebraMap R S) = ⊤)
    {K : Submodule R N} (hK : IsHausdorff I K)

include hI hK

/-- A separated submodule contains no nonzero submodule over an algebra
where the defining ideal becomes the unit ideal. -/
theorem Submodule.eq_bot_of_restrictScalars_le_isHausdorff {P : Submodule S N}
    (hP : P.restrictScalars R ≤ K) : P = ⊥ := by
  have h : IsHausdorff (I.map (algebraMap R S)) P := by
    rw [IsHausdorff.map_algebraMap_iff]
    exact IsHausdorff.of_injective I (inclusion hP) (inclusion_injective hP)
  rw [hI] at h
  exact Submodule.subsingleton_iff_eq_bot.mp h.subsingleton

namespace LinearMap

/-- A linear map into an adically separated bound is zero if the defining
ideal extends to the unit ideal. -/
theorem eq_zero_of_range_subset_isHausdorff {V : Type*} [AddCommMonoid V] [Module S V]
    {b : V →ₗ[S] N} (h : Set.range b ⊆ K) : b = 0 :=
  range_eq_bot.mp (Submodule.eq_bot_of_restrictScalars_le_isHausdorff hI hK h)

variable {V M : Type*} [AddCommGroup V] [Module S V] [AddCommGroup M] [Module S M]
    {π : V →ₗ[S] M} {b : V →ₗ[S] N}

/-- A single bound on the preimage of a set containing zero detects a
unique map on the quotient. Only the target bound needs separation. -/
theorem existsUnique_comp_eq_of_mapsTo_preimage (hp : Function.Surjective π)
    {L : Set M} (hL : 0 ∈ L) (h : Set.MapsTo b (π ⁻¹' L) K) :
    ∃! c : M →ₗ[S] N, c.comp π = b ∧ Set.MapsTo c L K := by
  have he : (ker π).map b = ⊥ := by
    apply Submodule.eq_bot_of_restrictScalars_le_isHausdorff hI hK
    rintro _ ⟨x, hx, rfl⟩
    exact h (show π x ∈ L by rw [mem_ker.mp hx]; exact hL)
  obtain ⟨c, hc, hu⟩ := (existsUnique_comp_eq_iff_ker_le b π hp).mpr (le_ker_iff_map.mpr he)
  refine ⟨c, ⟨hc, ?_⟩, fun _ hd ↦ hu _ hd.1⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hp y
  rw [← comp_apply, hc]
  exact h hy

end LinearMap
