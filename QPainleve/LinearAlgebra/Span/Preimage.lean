/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Span.ScalarTower

/-!
# Detecting semilinear maps on preimages

Suppose the elements of a submodule in the range of a function generate
it. In a commuting square we can test preservation on preimages. Only
the map between the ambient modules needs to respect the scalar actions.
-/

public section

open Set

namespace Submodule

variable {R S M N W V : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    {σ : R →+* S} {L : Submodule R M} {K : Submodule S N}
    {f : W → M} {g : V → N}

section

variable {A : Set W} (hL : span R (f '' A) = L)

include hL

/-- After any semilinear change of coefficients, the transported
representatives still generate the full transported submodule. -/
theorem span_image_of_commutes {a : W → V} {b : M →ₛₗ[σ] N}
    (h : ∀ w, g (a w) = b (f w)) :
    span S (g '' (a '' A)) = span S (b '' (L : Set M)) := by
  rw [Set.image_image]
  simp only [h]
  rw [← Set.image_image, ← span_image_span (S := S) b, hL]

/-- Preservation of the source submodule can be tested on representatives.
There is no generation assumption on the target. -/
theorem mapsTo_preimage_iff_of_commutes {a : W → V} {b : M →ₛₗ[σ] N}
    (h : ∀ w, g (a w) = b (f w)) :
    MapsTo a A (g ⁻¹' (K : Set N)) ↔ MapsTo b L K := by
  rw [mapsTo_iff_subset_preimage, ← image_subset_iff, ← image_subset_iff, ← span_le,
    span_image_of_commutes hL h, span_le, image_subset_iff, mapsTo_iff_subset_preimage]

/-- A set of representatives detects inclusion into an arbitrary submodule. -/
theorem subset_preimage_iff_of_span_image {P : Submodule R M} :
    A ⊆ f ⁻¹' (P : Set M) ↔ L ≤ P := by
  rw [← image_subset_iff, ← span_le, hL]

end

variable (hL : span R (f '' (f ⁻¹' (L : Set M))) = L)
    (hK : span S (g '' (g ⁻¹' (K : Set N))) = K)

include hL hK in
/-- In a commuting square of equivalences, bijectivity between the
preimages detects bijectivity between the generated submodules. -/
theorem bijOn_preimage_iff_of_commutes {τ : S →+* R}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] {a : W ≃ V} {b : M ≃ₛₗ[σ] N}
    (h : ∀ w, g (a w) = b (f w)) :
    BijOn a (f ⁻¹' (L : Set M)) (g ⁻¹' (K : Set N)) ↔ BijOn b L K := by
  have h₁ := mapsTo_preimage_iff_of_commutes (K := K) (b := b.toLinearMap) hL h
  have h₂ := mapsTo_preimage_iff_of_commutes (K := L) (a := a.symm)
    (b := b.symm.toLinearMap) hK (fun v ↦ by
      change f (a.symm v) = b.symm (g v)
      rw [LinearEquiv.eq_symm_apply, ← h, a.apply_symm_apply])
  exact ⟨fun h ↦ b.toEquiv.bijOn' (h₁.mp h.mapsTo) (h₂.mp (a.bijOn_symm.mpr h).mapsTo),
    fun h ↦ a.bijOn' (h₁.mpr h.mapsTo) (h₂.mpr (b.toEquiv.bijOn_symm.mpr h).mapsTo)⟩

end Submodule
