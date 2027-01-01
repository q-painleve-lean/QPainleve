/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion
import QPainleve.RingTheory.AdicCompletion.Factorization
import QPainleve.LinearAlgebra.Span.Preimage
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Detecting maps of Laurent factors on the uncompleted source

Given a spanning expansion into a punctured module, project it onto
one factor. The preimage of a spanning lattice in this factor detects
whether another linear map factors through that projection and respects
the lattice. No bound on the complementary directions is imposed.
-/

public section

open scoped LaurentSeries PowerSeries Pointwise
open Submodule TauCeti.LaurentSeries

namespace LinearMap

variable {R W V M N : Type*} [CommRing R] [AddCommMonoid W] [Module R W]
    [AddCommGroup V] [Module R V] [Module R⟦X⟧ V] [Module R⸨X⸩ V]
    [IsScalarTower R R⟦X⟧ V] [IsScalarTower R⟦X⟧ R⸨X⸩ V]
    [AddCommGroup M] [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup N] [Module R⟦X⟧ N] [Module R⸨X⸩ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    {f : W →ₗ[R] V} (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)
    {π : V →ₗ[R⸨X⸩] M} (hp : Function.Surjective π) {b : V →ₗ[R⸨X⸩] N}
    {L : Submodule R⟦X⟧ M} {K : Submodule R⟦X⟧ N}
    (hL : span R⸨X⸩ (L : Set M) = ⊤) (hK : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) K)

include hz hf hL

/-- A bound along any Laurent-linear map generates its full preimage lattice,
including the entire kernel of the map. -/
theorem span_image_preimage_comap_of_span_eq_top :
    span R⟦X⟧ (f '' {w | π (f w) ∈ L}) = L.comap (π.restrictScalars R⟦X⟧) := by
  refine f.span_image_preimage_eq_of_span_eq hz (L := L.comap (π.restrictScalars R⟦X⟧)) ?_
  exact (span_comap_eq_top_of_isLocalization (Submonoid.powers PowerSeries.X) π hL).trans hf.symm

include hp

include hK in
/-- Testing on the Laurent sections alone detects both factorization
of the completed map and preservation of the specified lattice. -/
theorem forall_mem_imp_of_expansion_iff_existsUnique :
    (∀ w, π (f w) ∈ L → b (f w) ∈ K) ↔
      ∃! c : M →ₗ[R⸨X⸩] N, c.comp π = b ∧ Set.MapsTo c L K := by
  constructor
  · intro h
    have H := QPainleve.mapsTo_preimage_iff_of_commutes
      (span_image_preimage_comap_of_span_eq_top (π := π) hz hf hL)
      (K := K) (a := f) (g := b) (b := b.restrictScalars R⟦X⟧) (fun _ ↦ rfl)
    refine existsUnique_comp_eq_of_mapsTo_preimage ?_ hK hp L.zero_mem (H.mp fun {w} hw ↦ h w hw)
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact IsLocalization.Away.algebraMap_isUnit _
  · rintro ⟨c, ⟨rfl, hc⟩, _⟩ w hw
    exact hc hw

/-- Equality of the two bounds on the source determines the unique
isomorphism between the two punctured quotients carrying one lattice
onto the other. The projections need not have chosen splittings. -/
theorem forall_mem_iff_of_expansion_iff_existsUnique
    (hb : Function.Surjective b)
    (hl : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) L)
    (hK : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) K) :
    (∀ w, π (f w) ∈ L ↔ b (f w) ∈ K) ↔
      ∃! e : M ≃ₗ[R⸨X⸩] N, e.toLinearMap.comp π = b ∧ Set.BijOn e L K := by
  constructor
  · intro h
    obtain ⟨c, ⟨hc, hc'⟩, _⟩ := (forall_mem_imp_of_expansion_iff_existsUnique
      hz hf hp hL hK (b := b)).mp fun w ↦ (h w).mp
    have hk : span R⸨X⸩ (K : Set N) = ⊤ := by
      have hs := Submodule.span_mono (R := R⸨X⸩) hc'.image_subset
      exact top_unique ((Submodule.span_image_eq_top_of_surjective (f := c) hL
        (Function.Surjective.of_comp (hc.symm ▸ hb))).ge.trans hs)
    obtain ⟨d, ⟨hd, hd'⟩, _⟩ := (forall_mem_imp_of_expansion_iff_existsUnique
      hz hf hb hk hl (b := π)).mp fun w ↦ (h w).mpr
    let e : M ≃ₗ[R⸨X⸩] N := LinearEquiv.ofLinearMap c d
      (by rw [← cancel_right hb, id_comp]; change c.comp (d.comp b) = b; rw [hd, hc])
      (by rw [← cancel_right hp, id_comp]; change d.comp (c.comp π) = π; rw [hc, hd])
    refine ⟨e, ⟨hc, e.toEquiv.bijOn' hc' hd'⟩, ?_⟩
    rintro e' ⟨he, _⟩
    exact LinearEquiv.toLinearMap_injective ((cancel_right hp).mp (he.trans hc.symm))
  · rintro ⟨e, ⟨rfl, he⟩, _⟩ w
    change π (f w) ∈ (L : Set M) ↔ e (π (f w)) ∈ (K : Set N)
    rw [← he.image_eq, e.injective.mem_set_image]

end LinearMap
