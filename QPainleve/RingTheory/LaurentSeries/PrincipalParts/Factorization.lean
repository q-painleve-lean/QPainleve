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
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-!
# Detecting maps of Laurent factors on the uncompleted source

Given a spanning expansion into a punctured module, project it onto
one factor. The preimage of a spanning lattice in this factor detects
whether another semilinear map factors through that projection and respects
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

section Semilinear

variable {σ : R⸨X⸩ →+* R⸨X⸩} {τ : R⟦X⟧ →+* R⟦X⟧}
    (hσ : ∀ a, σ (algebraMap R⟦X⟧ R⸨X⸩ a) = algebraMap R⟦X⟧ R⸨X⸩ (τ a))
    {g : V →ₛₗ[σ] N}

include hσ
omit hp in
/-- A semilinear map carries the full inverse image of a lattice into
a target bound exactly when it does so on the original vectors. -/
theorem forall_mem_imp_of_expansion_iff
    {K : Submodule R⟦X⟧ N} :
    (∀ w, π (f w) ∈ L → g (f w) ∈ K) ↔ ∀ x, π x ∈ L → g x ∈ K := by
  have H := QPainleve.mapsTo_preimage_iff_of_commutes
    (span_image_preimage_comap_of_span_eq_top (π := π) hz hf hL)
    (K := K) (a := f) (g := g) (b := g.restrictScalarsₛₗ hσ) (fun _ ↦ by
      rw [coe_restrictScalarsₛₗ])
  rw [coe_restrictScalarsₛₗ] at H
  exact ⟨fun h x hx ↦ H.mp (fun {w} hw ↦ h w hw) hx, fun h w ↦ h (f w)⟩

omit hp in
/-- Equality of bounds on the expansion range propagates to all vectors.
The larger inverse image spans because it contains the first one. -/
theorem forall_mem_iff_of_expansion_iff
    {K : Submodule R⟦X⟧ N} :
    (∀ w, π (f w) ∈ L ↔ g (f w) ∈ K) ↔ ∀ x, π x ∈ L ↔ g x ∈ K := by
  refine ⟨fun h ↦ ?_, fun h w ↦ h (f w)⟩
  have hm := (forall_mem_imp_of_expansion_iff hz hf hL hσ (π := π) (g := g) (K := K)).mp
    (fun w ↦ (h w).mp)
  let A := L.comap (π.restrictScalars R⟦X⟧)
  let B := K.comap (g.restrictScalarsₛₗ hσ)
  have hB (x : V) : x ∈ B ↔ g x ∈ K := by
    simp only [B, mem_comap, coe_restrictScalarsₛₗ]
  have he : A ≤ B := fun {x} hx ↦ (hB x).mpr (hm x hx)
  have hs : span R⸨X⸩ (B : Set V) = span R⸨X⸩ (Set.range f) := by
    rw [hf]
    exact top_unique ((span_comap_eq_top_of_isLocalization
      (Submonoid.powers PowerSeries.X) π hL).ge.trans (span_mono he))
  have heq : A = B := by
    rw [← f.span_image_preimage_eq_of_span_eq hz hs]
    rw [show f ⁻¹' (B : Set V) = {w | π (f w) ∈ L} from
      Set.ext fun w ↦ (hB (f w)).trans (h w).symm]
    exact (span_image_preimage_comap_of_span_eq_top hz hf hL).symm
  intro x
  rw [← hB, ← heq]
  rfl

include hK in
/-- Testing on the Laurent sections alone detects both factorization
of the semilinear map and preservation of the specified lattice. -/
theorem forall_mem_imp_of_expansion_iff_existsUniqueₛₗ [RingHomSurjective σ] :
    (∀ w, π (f w) ∈ L → g (f w) ∈ K) ↔
      ∃! c : M →ₛₗ[σ] N, c.comp π = g ∧ Set.MapsTo c L K := by
  rw [forall_mem_imp_of_expansion_iff hz hf hL hσ]
  constructor
  · intro h
    refine existsUnique_comp_eq_of_mapsTo_preimage ?_ hK hp L.zero_mem (fun {x} hx ↦ h x hx)
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact IsLocalization.Away.algebraMap_isUnit _
  · rintro ⟨c, ⟨rfl, hc⟩, _⟩ x hx
    exact hc hx

/-- Equality of the two bounds on the source determines the unique
semilinear isomorphism between the punctured quotients carrying one lattice
onto the other. The projections need not have chosen splittings. -/
theorem forall_mem_iff_of_expansion_iff_existsUniqueₛₗ
    {σ' : R⸨X⸩ →+* R⸨X⸩} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (hb : Function.Surjective g)
    (hl : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) L)
    (hK : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) K) :
    (∀ w, π (f w) ∈ L ↔ g (f w) ∈ K) ↔
      ∃! e : M ≃ₛₗ[σ] N, e.toLinearMap.comp π = g ∧ Set.BijOn e L K := by
  rw [forall_mem_iff_of_expansion_iff hz hf hL hσ]
  constructor
  · intro h
    have hu : (Ideal.span {(PowerSeries.X : R⟦X⟧)}).map (algebraMap R⟦X⟧ R⸨X⸩) = ⊤ := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
      exact IsLocalization.Away.algebraMap_isUnit _
    exact existsUnique_comp_eq_of_preimage_eq hu hK hu hl hp hb h
  · rintro ⟨e, ⟨rfl, he⟩, _⟩ x
    change π x ∈ (L : Set M) ↔ e (π x) ∈ (K : Set N)
    rw [← he.image_eq, e.injective.mem_set_image]

end Semilinear

include hK in
/-- Testing on the Laurent sections alone detects both factorization
of the completed map and preservation of the specified lattice. -/
theorem forall_mem_imp_of_expansion_iff_existsUnique :
    (∀ w, π (f w) ∈ L → b (f w) ∈ K) ↔
      ∃! c : M →ₗ[R⸨X⸩] N, c.comp π = b ∧ Set.MapsTo c L K := by
  exact forall_mem_imp_of_expansion_iff_existsUniqueₛₗ hz hf hp hL hK
    (τ := RingHom.id _) (fun _ ↦ rfl)

/-- Equality of the two bounds on the source determines the unique
isomorphism between the two punctured quotients carrying one lattice
onto the other. The projections need not have chosen splittings. -/
theorem forall_mem_iff_of_expansion_iff_existsUnique
    (hb : Function.Surjective b)
    (hl : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) L)
    (hK : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) K) :
    (∀ w, π (f w) ∈ L ↔ b (f w) ∈ K) ↔
      ∃! e : M ≃ₗ[R⸨X⸩] N, e.toLinearMap.comp π = b ∧ Set.BijOn e L K := by
  exact forall_mem_iff_of_expansion_iff_existsUniqueₛₗ hz hf hp hL
    (τ := RingHom.id _) (fun _ ↦ rfl) hb hl hK

end LinearMap
