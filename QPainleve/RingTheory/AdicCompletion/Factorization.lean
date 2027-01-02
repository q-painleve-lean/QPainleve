/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.Algebra.Module.LinearMap.Descend
import TauCeti.LinearAlgebra.LinearMap.Ker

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

variable {T V M : Type*} [AddCommGroup V]

/-- A single bound on the preimage of a set containing zero detects a
unique semilinear map on the quotient. Only the target bound needs separation.
The source scalars may be noncommutative. -/
theorem existsUnique_comp_eq_of_mapsTo_preimage
    [Semiring T] [Module T V] [AddCommMonoid M] [Module T M] {σ : T →+* S} [RingHomSurjective σ]
    {π : V →ₗ[T] M} {b : V →ₛₗ[σ] N}
    (hp : Function.Surjective π)
    {L : Set M} (hL : 0 ∈ L) (h : Set.MapsTo b (π ⁻¹' L) K) :
    ∃! c : M →ₛₗ[σ] N, c.comp π = b ∧ Set.MapsTo c L K := by
  have he : (ker π).map b = ⊥ := by
    apply Submodule.eq_bot_of_restrictScalars_le_isHausdorff hI hK
    rintro _ ⟨x, hx, rfl⟩
    exact h (show π x ∈ L by rw [mem_ker.mp hx]; exact hL)
  have hf (x y : V) (hxy : π x = π y) : b x = b y :=
    b.sub_mem_ker_iff_eq.mp (le_ker_iff_map.mpr he (by
      rw [mem_ker, sub_eq_add_neg, map_add, hxy, ← map_add, add_neg_cancel, map_zero]))
  refine ⟨π.descend hp b hf, ⟨π.descend_comp hp b hf, ?_⟩,
    fun k hk ↦ π.descend_unique hp b hf k hk.1⟩
  refine hp.forall.mpr fun x hx ↦ ?_
  rw [descend_apply]
  exact h hx

/-- If the preimages of two separated bounds coincide and the target
map is surjective, the induced map is a semilinear isomorphism. -/
theorem existsUnique_comp_eq_of_preimage_eq
    [CommRing T] [Module T V] [AddCommGroup M] [Module T M] {σ : T →+* S}
    {π : V →ₗ[T] M} {b : V →ₛₗ[σ] N}
    {τ : S →+* T} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    {A : Type*} [CommRing A] [Algebra A T] [Module A M] [IsScalarTower A T M]
    {J : Ideal A} (hJ : J.map (algebraMap A T) = ⊤)
    {L : Submodule A M} (hL : IsHausdorff J L)
    (hp : Function.Surjective π) (hb : Function.Surjective b)
    (h : ∀ x, π x ∈ L ↔ b x ∈ K) :
    ∃! c : M ≃ₛₗ[σ] N, c.toLinearMap.comp π = b ∧ Set.BijOn c L K := by
  obtain ⟨c, ⟨hc, _⟩, _⟩ := existsUnique_comp_eq_of_mapsTo_preimage hI hK hp L.zero_mem
    (b := b) (fun {x} hx ↦ (h x).mp hx)
  have he : ker b ≤ ker π := by
    apply le_ker_iff_map.mpr
    apply Submodule.eq_bot_of_restrictScalars_le_isHausdorff hJ hL
    rintro _ ⟨x, hx, rfl⟩
    exact (h x).mpr (by rw [mem_ker.mp hx]; exact K.zero_mem)
  have hi : Function.Injective c := by
    apply (injective_iff_map_eq_zero _).mpr
    refine hp.forall.mpr fun x ↦ ?_
    rw [← comp_apply, hc]
    exact fun hx ↦ he hx
  let e := LinearEquiv.ofBijective c ⟨hi, Function.Surjective.of_comp (hc.symm ▸ hb)⟩
  refine ⟨e, ⟨hc, e.toEquiv.bijOn (hp.forall.mpr fun x ↦ ?_)⟩, ?_⟩
  · change e (π x) ∈ K ↔ π x ∈ L
    rw [show e (π x) = b x from LinearMap.congr_fun hc x]
    exact (h x).symm
  · rintro e' ⟨he', _⟩
    exact LinearEquiv.toLinearMap_injective ((cancel_right hp).mp (he'.trans hc.symm))

end LinearMap
